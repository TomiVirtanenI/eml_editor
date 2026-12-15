import base64
import binascii
import ctypes
import io
import math
import mimetypes
import os
import re
import shutil
import subprocess
import tempfile
import tkinter as tk
import webbrowser
from copy import deepcopy
from email import policy
from email.message import EmailMessage
from email.parser import BytesParser
from html.parser import HTMLParser
from pathlib import Path
from tkinter import filedialog, messagebox, simpledialog, ttk
from urllib.parse import unquote, unquote_to_bytes, urlparse
from urllib.request import Request, url2pathname, urlopen

try:
    from PIL import Image, ImageTk
except ImportError:  # Without Pillow only PNG and GIF images can be shown
    Image = ImageTk = None

MAX_INLINE_IMAGE_WIDTH = 640


def make_photo_image(data, max_width=MAX_INLINE_IMAGE_WIDTH, size=None):
    """Returns a tk image scaled to size=(w, h) (either may be None) and down to max_width, or None."""
    if Image is not None:
        try:
            img = Image.open(io.BytesIO(data))
            img.load()
            width, height = img.size
            want_w, want_h = size or (None, None)
            if want_w and want_h:
                width, height = want_w, want_h
            elif want_w:
                width, height = want_w, max(1, round(height * want_w / width))
            elif want_h:
                width, height = max(1, round(width * want_h / height)), want_h
            if width > max_width:
                height = max(1, round(height * max_width / width))
                width = max_width
            if (width, height) != img.size:
                img = img.resize((width, height), Image.LANCZOS)
            return ImageTk.PhotoImage(img)
        except Exception:
            return None
    try:
        photo = tk.PhotoImage(data=base64.b64encode(data))
    except tk.TclError:
        return None
    if photo.width() > max_width:
        photo = photo.subsample(math.ceil(photo.width() / max_width))
    return photo


class HTMLStripper(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.text = []

    def handle_data(self, data):
        self.text.append(data)

    def get_text(self):
        return "".join(self.text)


class TkHTMLRenderer(HTMLParser):
    """Renders basic HTML tags directly into a tkinter.Text widget."""

    BLOCK_TAGS = {"p", "div", "br", "tr", "section", "article", "header", "footer"}
    HEADING_TAGS = {"h1", "h2", "h3", "h4"}

    def __init__(self, text_widget):
        super().__init__(convert_charrefs=True)
        self.tw = text_widget
        self.tag_stack = []
        self.hidden_depth = 0
        self.link_counter = 0
        self.list_depth = 0
        self.image_counter = 0  # Ordinal of each <img> tag, used to find it again when editing
        self.images = []  # Keeps references so Tk doesn't garbage-collect images
        text_widget.inline_images = self.images

    def _active_tags(self):
        tags = []
        for t in self.tag_stack:
            if t in ("b", "strong"):
                tags.append("bold")
            elif t in ("i", "em"):
                tags.append("italic")
            elif t == "u":
                tags.append("underline")
            elif t in ("h1", "h2"):
                tags.append("h1")
            elif t in ("h3", "h4"):
                tags.append("h2")
            elif t == "blockquote":
                tags.append("quote")
            elif t in ("code", "pre"):
                tags.append("code")
            elif t.startswith("link_"):
                tags.append(t)
        return tuple(tags)

    def _newline(self, count=1):
        current = self.tw.get("1.0", "end-1c")
        if not current:
            return
        trailing = len(current) - len(current.rstrip("\n"))
        needed = max(0, count - trailing)
        if needed > 0:
            self.tw.insert(tk.END, "\n" * needed)

    def handle_starttag(self, tag, attrs):
        tag = tag.lower()
        if tag in ("script", "style", "head"):
            self.hidden_depth += 1
            return
        if self.hidden_depth:
            return

        if tag in ("meta", "link", "input", "col", "wbr", "area", "base"):
            return
        if tag == "br":
            self.tw.insert(tk.END, "\n")
            return
        if tag == "img":
            self._insert_image(dict(attrs))
            return
        if tag == "hr":
            self._newline(1)
            self.tw.insert(tk.END, "─" * 50 + "\n", ("hr",))
            return
        if tag in self.HEADING_TAGS:
            self._newline(2)
        elif tag in self.BLOCK_TAGS:
            self._newline(1)
        elif tag in ("ul", "ol"):
            self.list_depth += 1
            self._newline(1)
        elif tag == "li":
            self._newline(1)
            indent = "  " * max(0, self.list_depth - 1)
            self.tw.insert(tk.END, f"{indent}• ")
        elif tag == "a":
            href = dict(attrs).get("href")
            if href:
                self.link_counter += 1
                link_tag = f"link_{self.link_counter}"
                self.tw.tag_configure(link_tag, foreground="#0066cc", underline=True)
                self.tw.tag_bind(
                    link_tag, "<Button-1>", lambda _e, url=href: webbrowser.open(url)
                )
                self.tw.tag_bind(
                    link_tag, "<Enter>", lambda _e: self.tw.config(cursor="hand2")
                )
                self.tw.tag_bind(
                    link_tag, "<Leave>", lambda _e: self.tw.config(cursor="")
                )
                self.tag_stack.append(link_tag)
                return

        self.tag_stack.append(tag)

    _remote_cache = {}
    MAX_REMOTE_IMAGE_BYTES = 10 * 1024 * 1024

    @classmethod
    def _fetch_remote_image(cls, url):
        """Downloads a remote image (cached per session); returns None on any failure."""
        if url in cls._remote_cache:
            return cls._remote_cache[url]
        data = None
        try:
            request = Request(url, headers={"User-Agent": "Mozilla/5.0"})
            with urlopen(request, timeout=5) as response:
                if response.headers.get_content_maintype() == "image":
                    data = response.read(cls.MAX_REMOTE_IMAGE_BYTES + 1)
                    if len(data) > cls.MAX_REMOTE_IMAGE_BYTES:
                        data = None
        except (OSError, ValueError):
            data = None
        cls._remote_cache[url] = data
        return data

    @staticmethod
    def _css_size(attrs, name):
        """Reads a pixel size from the width/height attribute or the style attribute."""
        raw = attrs.get(name) or ""
        match = re.fullmatch(r"\s*(\d+(?:\.\d+)?)\s*(?:px)?\s*", raw)
        if not match:
            match = re.search(
                rf"(?<![\w-]){name}\s*:\s*(\d+(?:\.\d+)?)px", attrs.get("style") or "", re.I
            )
        return max(1, round(float(match.group(1)))) if match else None

    def _fit_width(self):
        width = self.tw.winfo_width()
        return width - 40 if width > 140 else MAX_INLINE_IMAGE_WIDTH

    def _insert_image(self, attrs):
        self.image_counter += 1
        image_tag = f"img_{self.image_counter - 1}"
        src = attrs.get("src") or ""
        size = (self._css_size(attrs, "width"), self._css_size(attrs, "height"))
        fit = self._fit_width()
        photo = None
        if src.startswith("data:image/") and "," in src:
            header, payload = src.split(",", 1)
            try:
                data = (
                    base64.b64decode(unquote(payload))
                    if ";base64" in header
                    else unquote_to_bytes(payload)
                )
                photo = make_photo_image(data, fit, size)
            except (binascii.Error, ValueError):
                photo = None
        elif src.lower().startswith(("http://", "https://")):
            data = self._fetch_remote_image(src)
            if data:
                photo = make_photo_image(data, fit, size)
        elif src.lower().startswith("file:"):
            try:
                data = Path(url2pathname(urlparse(src).path)).read_bytes()
                photo = make_photo_image(data, fit, size)
            except OSError:
                photo = None
        start = self.tw.index("end-1c")
        if photo is not None:
            self.images.append(photo)
            self.tw.image_create(tk.END, image=photo)
        else:
            alt = (attrs.get("alt") or "").strip()
            if not alt:
                return
            self.tw.insert(tk.END, f"[{alt}]", self._active_tags())
        self.tw.tag_add(image_tag, start, "end-1c")

    def handle_endtag(self, tag):
        tag = tag.lower()
        if tag in ("script", "style", "head") and self.hidden_depth:
            self.hidden_depth -= 1
            return
        if self.hidden_depth:
            return

        if tag in self.HEADING_TAGS or tag in self.BLOCK_TAGS:
            if tag == "tr" and self.tw.get("end-2c", "end-1c") == "\t":
                self.tw.delete("end-2c", "end-1c")
            self._newline(1)
        elif tag in ("td", "th"):
            self.tw.insert(tk.END, "\t")
        elif tag in ("ul", "ol"):
            self.list_depth = max(0, self.list_depth - 1)
            self._newline(1)

        if tag == "a":
            for i in range(len(self.tag_stack) - 1, -1, -1):
                if self.tag_stack[i].startswith("link_") or self.tag_stack[i] == "a":
                    self.tag_stack.pop(i)
                    break
        elif tag in self.tag_stack:
            for i in range(len(self.tag_stack) - 1, -1, -1):
                if self.tag_stack[i] == tag:
                    self.tag_stack.pop(i)
                    break

    def handle_data(self, data):
        if self.hidden_depth:
            return
        if "pre" not in self.tag_stack:
            text = " ".join(data.split())
            if not text:
                if data and data[0].isspace():
                    self.tw.insert(tk.END, " ", self._active_tags())
                return
            if data[0].isspace():
                text = " " + text
            if data[-1].isspace():
                text = text + " "
        else:
            text = data

        self.tw.insert(tk.END, text, self._active_tags())


UU_BEGIN_RE = re.compile(r"^begin\s+[0-7]{3}\s+(.+?)\s*$", re.MULTILINE)


def decode_uuencode_blocks(text):
    """Extracts and decodes 'begin 666 filename ... end' blocks from text."""
    attachments = []
    cleaned_parts = []
    pos = 0

    while True:
        match = UU_BEGIN_RE.search(text, pos)
        if not match:
            cleaned_parts.append(text[pos:])
            break

        cleaned_parts.append(text[pos : match.start()])
        filename = match.group(1).strip()
        lines = text[match.end() :].splitlines(keepends=True)

        decoded_chunks = bytearray()
        consumed_chars = 0
        ended = False

        for line in lines:
            consumed_chars += len(line)
            stripped = line.rstrip("\r\n")
            if stripped == "end":
                ended = True
                break
            if not stripped or stripped == "`":
                continue

            length_char = ord(stripped[0])
            expected_bytes = (length_char - 32) & 0x3F
            if expected_bytes == 0:
                continue

            expected_chars = 1 + ((expected_bytes + 2) // 3) * 4
            padded = stripped.ljust(expected_chars, " ")[:expected_chars]

            try:
                decoded_chunks.extend(binascii.a2b_uu(padded.encode("ascii")))
            except binascii.Error:
                try:
                    decoded_chunks.extend(binascii.a2b_uu(stripped.encode("ascii")))
                except binascii.Error:
                    pass

        if ended and decoded_chunks:
            attachments.append(
                {
                    "filename": os.path.basename(filename) or "uuencoded_file.bin",
                    "data": bytes(decoded_chunks),
                    "source": "UUencode",
                    "block_index": len(attachments),
                }
            )
            pos = match.end() + consumed_chars
        else:
            cleaned_parts.append(text[match.start() : match.end()])
            pos = match.end()

    return "".join(cleaned_parts), attachments


class EmlEditorApp:
    def __init__(self, root):
        self.root = root
        self.lang = "fi"  # Default language: "en" (English) or "fi" (Finnish)
        self.root.geometry("1120x740")
        self.messages = []  # List of dicts: {"path": Path, "message": EmailMessage, "edited": bool}
        self._visible_indexes = []
        self.search_var = tk.StringVar()
        self.search_fields = {"subject", "sender"}
        self.advanced_search = {}
        self.advanced_search_mode = "all"
        self.search_live_update = False
        self.current_attachments = []
        self.current_html = None
        self.current_text = None
        self.show_html_var = tk.BooleanVar(value=True)
        self.edit_body_var = tk.BooleanVar(value=False)
        self._drop_windows = []
        self._drop_callback = None

        self._build_ui()
        self._apply_app_icon()
        self._bind_shortcuts()
        self.root.protocol("WM_DELETE_WINDOW", self._close)
        self.root.update_idletasks()
        self._enable_file_drop()

    def _apply_app_icon(self):
        """Sets the window/taskbar icon (envelope with an edit marker)."""
        data = (
            "iVBORw0KGgoAAAANSUhEUgAAACAAAAAgCAYAAABzenr0AAADCklEQVR42s2X60tUURTF/RPmLwh7me+eWIiZTj5mppQkszCpSc0QEqQPPUhLxPJRaUoP09IUI8ySMhWz8kIFSUpooB/EKLLSIIIMCvqyO+vC2Z7RO6Pp9bHhx8jcfdZa59x9B6+X11Ire+dhp6MzQ3M8zSBTEZrQdmts60i3CDQBzTPwsEwJENuepglogdBczKNbU50xram0kMCTA0S1ODUBLTATp2B9eJAWAw4Q2XyAFgMOEHE/hRYDDhDeuJ8kwZd30LKTYRSYZ6PSZzWmAC1oQlv14gBb7yaTJEg02coP6QvwOfJjlGZbWKtqQVv14gBhd/aRJKjUQT///KJjTef4JF6/f/vf5lgjdw4taEJb9eIAofV7SRJ4yc4it17d0wUAjnKmhV65DhqyoK16cYAtt5NIEnDR7iI28HWId5Jef0rfibvCNfTIk8NataCtenGAzTWJJAm4YDMUTqrK0oVDixOnCMuguIYe9BoFhbbqxQFCbu4miX9JrNsd5j0u59019bbz9/hbnhJ63BW0VS8OsKkqgSR+xbEe7++TgRcuw6UOK655KmirXhxgY+UukvgWxUw7ZDhu+XjJR8zotkwuaKteHGDDtXiS+BZGz2jScY9x3MDTYKoVUpZAqhcHWHcljiRrzkfTXGv891+63j5E9rNdtDarjZKKXlJX/xh9Gf9Gjrp09uIAweU7SeJTEDXnAGkV3brxZB51j1DP53fsxQGCyhwk8SnYPidzmBiZg7Djnfrp7Gk4qntxAPxCSTAoq/Kts6L7Yx/lNvS7DQB6hr5TkXZD9+IA/iU2MoM3n/opu7p32gCFzyv1fg7gJ3ZtBnU9zTO6BQm1mXo/B/AVk28G1qsp+hxg6o0CNGgfaHBsmPs5gJh8DdNvBidaSvRdYhawYxjjccRjiN+L+Oojsnfin9LV+VbnbAfPiMzGXBocHXZ5Oh70dVBERTL3wNPl3WBlXqQmIDNZXxhHybXZRte0KW9GK85EWASagOYZeFjcviMuz9nm9M4J17xPh5OpCE1oL7m38X8Hfu/qIyTuFQAAAABJRU5ErkJggg=="
        )
        self._app_icon = tk.PhotoImage(data=data)
        self.root.iconphoto(True, self._app_icon)

    def tr(self, key, **kwargs):
        """Centralized localization dictionary (English + Finnish)."""
        strings = {
            "en": {
                "app_title": "EML Viewer & Editor",
                "btn_open_files": "Open EML files…",
                "btn_open_folder": "Open folder…",
                "btn_save_selected": "Save selected EML…",
                "btn_save_edited": "Save all edited (0)",
                "btn_save_edited_n": "Save all edited ({n})",
                "btn_lang_toggle": "Suomi",
                "status_count": "Loaded EML files: {total}",
                "status_loading": "Reading EML files: {processed}/{total}",
                "frame_messages": "Emails (Ctrl/Shift = multi-select)",
                "lbl_search": "Search:",
                "btn_search_settings": "Fields…",
                "dlg_search_settings": "Search fields",
                "search_settings_hint": (
                    "Check fields for quick search. Enter field-specific terms separately.\n"
                    "Quick search and field-specific terms both filter the results."
                ),
                "search_match_mode": "Match field-specific terms:",
                "search_match_all": "All",
                "search_match_any": "Any",
                "search_clear_terms": "Clear terms",
                "search_subject": "Subject",
                "search_sender": "Sender",
                "search_to": "Recipient (To)",
                "search_cc": "Copy (Cc)",
                "search_body": "Message body",
                "search_attachments": "Attachment names",
                "search_filename": "File name",
                "search_apply": "Apply",
                "search_update": "Update now",
                "search_cancel": "Cancel",
                "search_none_title": "No search fields",
                "search_none_body": "Select at least one search field.",
                "btn_select_all": "Select all",
                "btn_clear_sel": "Clear selection",
                "btn_close_sel": "Close selected",
                "btn_copy_sel": "Copy selected",
                "btn_move_sel": "Move selected",
                "dlg_copy_sel": "Choose destination folder for {n} selected EML files",
                "dlg_move_sel": "Choose destination folder to move {n} selected EML files",
                "msg_move_confirm": "Move {n} selected EML file(s) and remove them from the list?",
                "msg_copied": "Copied {n} EML file(s) to:\n{folder}",
                "msg_moved": "Moved {n} EML file(s) to:\n{folder}",
                "frame_details": "Message details & editing",
                "message_status_saved": "Status: Saved",
                "message_status_edited": "Status: Modified (unsaved)",
                "message_status_multi": "Status: {edited} modified (unsaved), {saved} saved",
                "lbl_multi_summary": (
                    "Selected {count} emails.\n"
                    "Total attachments in selected messages: {att_count}\n\n"
                    "Use toolbar buttons to save all selected EML files or open the attachments dialog."
                ),
                "btn_show_att": "Show attachments (0)",
                "btn_show_att_n": "Show attachments ({n})",
                "btn_save_images": "Save images ({n})",
                "btn_add_att": "Add attachments…",
                "dlg_add_att": "Select attachments to add",
                "menu_image_source": "Show image source",
            "btn_copy_source": "Copy source",
            "img_src_cid": "Embedded in the message (Content-ID: {cid})",
            "img_src_part": "Image part: {ctype}, {size} bytes",
            "img_src_data": "Embedded data URI ({header}), {size} characters",
            "img_src_url": "Remote image (URL):",
            "img_src_none": "The image has no src attribute.",
            "menu_replace_image_url": "Replace image from URL…",
            "menu_replace_image_folder": "Replace image from folder…",
            "menu_link_image_folder": "Link image from folder…",
            "menu_download_images": "Download remote images into message",
            "menu_download_images_folder": "Download remote images to folder and link…",
            "menu_save_images": "Save images to folder…",
            "menu_add_folder_images": "Add images from folder…",
            "menu_link_folder_images": "Link images from folder into message…",
            "dlg_add_folder_images": "Select folder with images",
            "msg_no_folder_images": "No images found in the folder.",
            "dlg_save_images": "Select folder for images",
            "msg_images_saved": "Saved: {ok}, failed: {fail}",
            "msg_images_downloaded": "Downloaded: {ok}, failed: {fail}",
            "lbl_image_url": "Image URL:",
                "dlg_replace_image": "Select replacement image",
                "ft_images": "Images",
                "msg_img_replace_err": "Could not replace the image:\n{err}",
                "msg_att_add_err": "Could not add attachments:\n{err}",
                "btn_open_browser": "Open in browser",
                "btn_save_html": "Save HTML",
                "dlg_save_html": "Save HTML file as",
                "ft_html": "HTML files",
                "chk_show_html": "Show HTML formatting",
                "frame_headers": "Headers (double-click Value to edit)",
                "col_field": "Field",
                "col_value": "Value",
                "frame_body": "Message body",
                "btn_apply_body": "Apply body changes",
                "btn_cancel_body": "Cancel",
                "no_subject": "(No subject)",
                "unknown_sender": "Unknown",
                "dlg_open_files": "Select EML files to open",
                "ft_eml": "EML emails",
                "ft_all": "All files",
                "dlg_open_folder": "Select folder containing EML files",
                "msg_no_files_title": "No files",
                "msg_no_files_body": "No .eml files were found.",
                "msg_err_title": "Error",
                "msg_err_read": "Failed to read {name}:\n{err}",
                "msg_warn_title": "Cannot edit",
                "msg_dup_header": "The '{field}' header appears multiple times and cannot be edited here.",
                "msg_invalid_header": "Invalid header value:\n{err}",
                "msg_body_applied_title": "Body updated",
                "msg_body_applied": "Body changes applied in memory. Save the EML file to write to disk.",
                "msg_no_text": "(No readable text content)",
                "msg_browser_err": "Failed to open in browser:\n{err}",
                "dlg_save_eml": "Save EML file as",
                "dlg_save_multi_eml": "Choose destination folder for {n} EML files",
                "dlg_save_edited": "Choose folder for {n} edited EML files",
                "msg_saved_title": "Saved",
                "msg_saved_file": "File saved:\n{path}",
                "msg_saved_multi": "Saved {n} EML files to folder:\n{folder}",
                "msg_save_err": "Save failed:\n{err}",
                "msg_no_att_title": "No attachments",
                "msg_no_att_body": "Selected messages have no attachments.",
                "dlg_save_att_folder": "Choose destination folder for attachments ({n} files)",
                "msg_att_saved": "Saved {n} attachment(s) to folder:\n{folder}",
                "dlg_att_title": "Attachments ({n})",
                "lbl_att_hint": "Select attachments (Ctrl/Shift = multi-select):",
                "btn_att_open": "Open",
                "btn_att_save_sel": "Save selected…",
                "btn_close": "Close",
                "msg_att_open_err": "Could not open attachment:\n{err}",
                "dlg_att_save_as": "Save attachment as",
                "msg_att_saved_one": "Attachment saved:\n{path}",
                "btn_att_remove": "Remove selected",
                "msg_att_remove_confirm": "Remove {n} selected attachment(s) from the message?",
            },
            "fi": {
                "app_title": "EML-luku- ja muokkausohjelma",
                "btn_open_files": "Valitse EML-tiedostot…",
                "btn_open_folder": "Avaa kansio…",
                "btn_save_selected": "Tallenna valitut EML…",
                "btn_save_edited": "Tallenna kaikki muutetut (0)",
                "btn_save_edited_n": "Tallenna kaikki muutetut ({n})",
                "btn_lang_toggle": "English",
                "status_count": "Ladattuja EML-tiedostoja: {total}",
                "status_loading": "Luettu: {processed}/{total} EML-tiedostoa",
                "frame_messages": "Sähköpostit (Ctrl/Shift = monivalinta)",
                "lbl_search": "Hae:",
                "btn_search_settings": "Kentät…",
                "dlg_search_settings": "Haun kentät",
                "search_settings_hint": (
                    "Valitse rastilla pikahaun kentät. Kirjoita kenttäkohtaiset hakusanat erikseen.\n"
                    "Pikahaku ja kenttäkohtaiset ehdot rajaavat tuloksia yhdessä."
                ),
                "search_match_mode": "Kenttäkohtaisten ehtojen täsmäys:",
                "search_match_all": "Kaikki",
                "search_match_any": "Vähintään yksi",
                "search_clear_terms": "Tyhjennä hakusanat",
                "search_subject": "Aihe",
                "search_sender": "Lähettäjä",
                "search_to": "Vastaanottaja (To)",
                "search_cc": "Kopio (Cc)",
                "search_body": "Viestin sisältö",
                "search_attachments": "Liitteiden nimet",
                "search_filename": "Tiedostonimi",
                "search_apply": "Hyväksy",
                "search_update": "Päivitä samantien",
                "search_cancel": "Peruuta",
                "search_none_title": "Ei hakukenttiä",
                "search_none_body": "Valitse vähintään yksi hakukenttä.",
                "btn_select_all": "Valitse kaikki",
                "btn_clear_sel": "Poista valinta",
                "btn_close_sel": "Sulje valitut",
                "btn_copy_sel": "Kopioi valitut",
                "btn_move_sel": "Siirrä valitut",
                "dlg_copy_sel": "Valitse kohdekansio {n} valitulle EML-tiedostolle",
                "dlg_move_sel": "Valitse kohdekansio {n} valitun EML-tiedoston siirtämiseen",
                "msg_move_confirm": "Siirretäänkö {n} valittu(a) EML-tiedosto(a) ja poistetaanko ne listalta?",
                "msg_copied": "Kopioitu {n} EML-tiedosto(a) kansioon:\n{folder}",
                "msg_moved": "Siirretty {n} EML-tiedosto(a) kansioon:\n{folder}",
                "frame_details": "Viestin tiedot ja muokkaus",
                "message_status_saved": "Tila: Tallennettu",
                "message_status_edited": "Tila: Muokattu (tallentamatta)",
                "message_status_multi": "Tila: {edited} muokattu (tallentamatta), {saved} tallennettu",
                "lbl_multi_summary": (
                    "Valittuna {count} sähköpostia.\n"
                    "Liitteitä yhteensä valituissa viesteissä: {att_count} kpl\n\n"
                    "Voit tallentaa valitut EML-tiedostot yläpalkista tai tarkastella liitteitä Näytä liitteet -napista."
                ),
                "btn_show_att": "Näytä liitteet (0)",
                "btn_show_att_n": "Näytä liitteet ({n})",
                "btn_save_images": "Tallenna kuvat ({n})",
                "btn_add_att": "Lisää liitteitä…",
                "dlg_add_att": "Valitse lisättävät liitteet",
                "menu_image_source": "Näytä kuvan lähde",
            "btn_copy_source": "Kopioi lähde",
            "img_src_cid": "Upotettu viestiin (Content-ID: {cid})",
            "img_src_part": "Kuvaosa: {ctype}, {size} tavua",
            "img_src_data": "Upotettu data-URI ({header}), {size} merkkiä",
            "img_src_url": "Etäkuva (URL):",
            "img_src_none": "Kuvalla ei ole src-attribuuttia.",
            "menu_replace_image_url": "Korvaa kuva URL-osoitteesta…",
            "menu_replace_image_folder": "Korvaa kuva kansiosta…",
            "menu_link_image_folder": "Linkitä kuva kansiosta…",
            "menu_download_images": "Lataa etäkuvat viestiin",
            "menu_download_images_folder": "Lataa etäkuvat kansioon ja linkitä…",
            "menu_save_images": "Tallenna kuvat kansioon…",
            "menu_add_folder_images": "Lisää kansion kuvat viestiin…",
            "menu_link_folder_images": "Linkitä kansion kuvat viestiin…",
            "dlg_add_folder_images": "Valitse kuvakansio",
            "msg_no_folder_images": "Kansiosta ei löytynyt kuvia.",
            "dlg_save_images": "Valitse kansio kuville",
            "msg_images_saved": "Tallennettu: {ok}, epäonnistui: {fail}",
            "msg_images_downloaded": "Ladattu: {ok}, epäonnistui: {fail}",
            "lbl_image_url": "Kuvan URL-osoite:",
                "dlg_replace_image": "Valitse korvaava kuva",
                "ft_images": "Kuvat",
                "msg_img_replace_err": "Kuvan korvaaminen epäonnistui:\n{err}",
                "msg_att_add_err": "Liitteiden lisääminen epäonnistui:\n{err}",
                "btn_open_browser": "Avaa selaimessa",
                "btn_save_html": "Tallenna HTML",
                "dlg_save_html": "Tallenna HTML-tiedosto nimellä",
                "ft_html": "HTML-tiedostot",
                "chk_show_html": "Näytä HTML-muotoilu",
                "frame_headers": "Otsikkotiedot (kaksoisklikkaa arvoa muokataksesi)",
                "col_field": "Kenttä",
                "col_value": "Arvo",
                "frame_body": "Viestin sisältö (Body)",
                "btn_apply_body": "Hyväksy tekstin muutokset",
                "btn_cancel_body": "Peruuta",
                "no_subject": "(Ei aihetta)",
                "unknown_sender": "Tuntematon",
                "dlg_open_files": "Valitse luettavat EML-tiedostot",
                "ft_eml": "EML-sähköpostit",
                "ft_all": "Kaikki tiedostot",
                "dlg_open_folder": "Valitse kansio, jossa on EML-tiedostoja",
                "msg_no_files_title": "Ei tiedostoja",
                "msg_no_files_body": ".eml-tiedostoja ei löytynyt.",
                "msg_err_title": "Virhe",
                "msg_err_read": "Virhe luettaessa {name}:\n{err}",
                "msg_warn_title": "Ei voi muokata",
                "msg_dup_header": "Kenttä '{field}' esiintyy useamman kerran eikä sitä voi muokata tässä.",
                "msg_invalid_header": "Virheellinen otsikkoarvo:\n{err}",
                "msg_body_applied_title": "Teksti päivitetty",
                "msg_body_applied": "Viestitekstin muutokset on otettu käyttöön muistissa. Tallenna EML-tiedosto tallentaaksesi muutokset levylle.",
                "msg_no_text": "(Ei luettavaa tekstisisältöä)",
                "msg_browser_err": "Avaaminen selaimessa epäonnistui:\n{err}",
                "dlg_save_eml": "Tallenna EML-tiedosto nimellä",
                "dlg_save_multi_eml": "Valitse kohdekansio {n} EML-tiedostolle",
                "dlg_save_edited": "Valitse kohdekansio {n} muokatulle EML-tiedostolle",
                "msg_saved_title": "Tallennettu",
                "msg_saved_file": "Tiedosto tallennettu:\n{path}",
                "msg_saved_multi": "Tallennettu {n} EML-tiedostoa kansioon:\n{folder}",
                "msg_save_err": "Tallennus epäonnistui:\n{err}",
                "msg_no_att_title": "Ei liitteitä",
                "msg_no_att_body": "Valituissa viesteissä ei ole liitteitä.",
                "dlg_save_att_folder": "Valitse kohdekansio liitteille ({n} kpl)",
                "msg_att_saved": "Tallennettu {n} liitettä kansioon:\n{folder}",
                "dlg_att_title": "Liitteet ({n} kpl)",
                "lbl_att_hint": "Valitse liitteet listasta (Ctrl/Shift = monivalinta):",
                "btn_att_open": "Avaa",
                "btn_att_save_sel": "Tallenna valitut…",
                "btn_close": "Sulje",
                "msg_att_open_err": "Liitettä ei voitu avata:\n{err}",
                "dlg_att_save_as": "Tallenna liite nimellä",
                "msg_att_saved_one": "Liite tallennettu:\n{path}",
                "btn_att_remove": "Poista valitut",
                "msg_att_remove_confirm": "Poistetaanko {n} valittua liitettä viestistä?",
            },
        }
        template = strings.get(self.lang, strings["fi"]).get(key, key)
        return template.format(**kwargs) if kwargs else template

    def _toggle_language(self):
        self.lang = "fi" if self.lang == "en" else "en"
        self._apply_translations()

    def _apply_translations(self):
        self.root.title(self.tr("app_title"))
        self.btn_open_files.config(text=self.tr("btn_open_files"))
        self.btn_open_folder.config(text=self.tr("btn_open_folder"))
        self.save_one_btn.config(text=self.tr("btn_save_selected"))
        self.lang_btn.config(text=self.tr("btn_lang_toggle"))

        self.list_frame.config(text=self.tr("frame_messages"))
        self.search_label.config(text=self.tr("lbl_search"))
        self.search_settings_btn.config(text=self.tr("btn_search_settings"))
        self.btn_select_all.config(text=self.tr("btn_select_all"))
        self.btn_clear_sel.config(text=self.tr("btn_clear_sel"))
        self.btn_close_sel.config(text=self.tr("btn_close_sel"))
        self.btn_copy_sel.config(text=self.tr("btn_copy_sel"))
        self.btn_move_sel.config(text=self.tr("btn_move_sel"))

        self.details_frame.config(text=self.tr("frame_details"))
        self.images_btn.config(text=self.tr("btn_save_images", n=0))
        self.browser_btn.config(text=self.tr("btn_open_browser"))
        self.save_html_btn.config(text=self.tr("btn_save_html"))
        self.html_check.config(text=self.tr("chk_show_html"))

        self.headers_frame.config(text=self.tr("frame_headers"))
        self.headers_tree.heading("field", text=self.tr("col_field"))
        self.headers_tree.heading("value", text=self.tr("col_value"))

        self.body_frame.config(text=self.tr("frame_body"))
        self.apply_body_btn.config(text=self.tr("btn_apply_body"))
        self.cancel_body_btn.config(text=self.tr("btn_cancel_body"))

        self._refresh_list_labels()
        self._update_edited_counter()
        self._on_message_selected()

    def _bind_shortcuts(self):
        self.root.bind("<Control-s>", lambda _e: self.save_selected_eml())
        self.root.bind("<Control-S>", lambda _e: self.save_all_edited())
        self.root.bind("<Control-o>", lambda _e: self.select_files())
        self.root.bind("<Control-O>", lambda _e: self.select_files())
        self.root.bind("<Control-e>", lambda _e: self._toggle_shortcut_edit())
        self.root.bind("<Control-E>", lambda _e: self._toggle_shortcut_edit())

    def _toggle_shortcut_edit(self):
        if len(self._selected_indexes()) == 1:
            self.edit_body_var.set(not self.edit_body_var.get())
            self._toggle_body_edit_mode()

    def _close(self):
        self._disable_file_drop()
        self.root.destroy()

    def _enable_file_drop(self):
        """Enables native Windows drag-and-drop onto any widget in the window."""
        if os.name != "nt":
            return

        from ctypes import wintypes

        subclass_proc_type = ctypes.WINFUNCTYPE(
            ctypes.c_ssize_t,
            wintypes.HWND,
            wintypes.UINT,
            wintypes.WPARAM,
            wintypes.LPARAM,
            ctypes.c_size_t,
            ctypes.c_size_t,
        )
        self._set_window_subclass = ctypes.windll.comctl32.SetWindowSubclass
        self._set_window_subclass.argtypes = [
            wintypes.HWND,
            subclass_proc_type,
            ctypes.c_size_t,
            ctypes.c_size_t,
        ]
        self._set_window_subclass.restype = wintypes.BOOL

        self._remove_window_subclass = ctypes.windll.comctl32.RemoveWindowSubclass
        self._remove_window_subclass.argtypes = [
            wintypes.HWND,
            subclass_proc_type,
            ctypes.c_size_t,
        ]
        self._remove_window_subclass.restype = wintypes.BOOL

        self._def_subclass_proc = ctypes.windll.comctl32.DefSubclassProc
        self._def_subclass_proc.argtypes = [
            wintypes.HWND,
            wintypes.UINT,
            wintypes.WPARAM,
            wintypes.LPARAM,
        ]
        self._def_subclass_proc.restype = ctypes.c_ssize_t

        self._drag_accept_files = ctypes.windll.shell32.DragAcceptFiles
        self._drag_accept_files.argtypes = [wintypes.HWND, wintypes.BOOL]

        self._drag_query_file = ctypes.windll.shell32.DragQueryFileW
        self._drag_query_file.argtypes = [
            wintypes.HANDLE,
            wintypes.UINT,
            wintypes.LPWSTR,
            wintypes.UINT,
        ]
        self._drag_query_file.restype = wintypes.UINT

        self._drag_finish = ctypes.windll.shell32.DragFinish
        self._drag_finish.argtypes = [wintypes.HANDLE]
        self._drag_subclass_id = id(self)

        def window_proc(hwnd, message, wparam, lparam, _subclass_id, _ref_data):
            if message == 0x0233:  # WM_DROPFILES
                try:
                    dropped = self._paths_from_drop(wparam)
                    self._handle_dropped_paths(dropped)
                finally:
                    self._drag_finish(wparam)
                return 0
            return self._def_subclass_proc(hwnd, message, wparam, lparam)

        self._drop_callback = subclass_proc_type(window_proc)
        try:
            for widget in self._all_widgets(self.root):
                hwnd = widget.winfo_id()
                if hwnd in self._drop_windows:
                    continue
                if not self._set_window_subclass(
                    hwnd,
                    self._drop_callback,
                    self._drag_subclass_id,
                    0,
                ):
                    raise ctypes.WinError()
                self._drop_windows.append(hwnd)
                self._drag_accept_files(hwnd, True)
        except OSError:
            self._disable_file_drop()

    @staticmethod
    def _all_widgets(widget):
        yield widget
        for child in widget.winfo_children():
            yield from EmlEditorApp._all_widgets(child)

    def _paths_from_drop(self, drop_handle):
        count = self._drag_query_file(drop_handle, 0xFFFFFFFF, None, 0)
        paths = []
        for index in range(count):
            length = self._drag_query_file(drop_handle, index, None, 0)
            buffer = ctypes.create_unicode_buffer(length + 1)
            self._drag_query_file(drop_handle, index, buffer, length + 1)
            paths.append(Path(buffer.value))
        return paths

    def _disable_file_drop(self):
        for hwnd in self._drop_windows:
            self._drag_accept_files(hwnd, False)
            self._remove_window_subclass(
                hwnd,
                self._drop_callback,
                self._drag_subclass_id,
            )
        self._drop_windows.clear()

    def _handle_dropped_paths(self, dropped_paths):
        eml_paths = []
        for p in dropped_paths:
            if p.is_dir():
                eml_paths.extend(sorted(p.glob("*.eml")))
            elif p.is_file() and p.suffix.lower() == ".eml":
                eml_paths.append(p)

        if not eml_paths:
            messagebox.showinfo(
                self.tr("msg_no_files_title"), self.tr("msg_no_files_body")
            )
            return

        self._load_paths(eml_paths, append=True)

    def _build_ui(self):
        toolbar = ttk.Frame(self.root, padding=8)
        toolbar.pack(fill=tk.X)

        self.btn_open_files = ttk.Button(toolbar, command=self.select_files)
        self.btn_open_files.pack(side=tk.LEFT, padx=(0, 6))

        self.btn_open_folder = ttk.Button(toolbar, command=self.select_folder)
        self.btn_open_folder.pack(side=tk.LEFT, padx=(0, 6))

        ttk.Separator(toolbar, orient=tk.VERTICAL).pack(side=tk.LEFT, fill=tk.Y, padx=6)

        self.save_one_btn = ttk.Button(
            toolbar, command=self.save_selected_eml, state=tk.DISABLED
        )
        self.save_one_btn.pack(side=tk.LEFT, padx=(0, 6))

        self.save_all_btn = ttk.Button(
            toolbar, command=self.save_all_edited, state=tk.DISABLED
        )
        self.save_all_btn.pack(side=tk.LEFT, padx=(0, 6))

        self.lang_btn = ttk.Button(toolbar, command=self._toggle_language)
        self.lang_btn.pack(side=tk.RIGHT, padx=(8, 0))

        self.status_label = ttk.Label(self.root, anchor=tk.E)
        self.status_label.pack(side=tk.BOTTOM, fill=tk.X, padx=8, pady=(0, 8))

        paned = ttk.PanedWindow(self.root, orient=tk.HORIZONTAL)
        paned.pack(fill=tk.BOTH, expand=True, padx=8, pady=(0, 8))

        # Left pane: multi-select email list
        self.list_frame = ttk.LabelFrame(paned, padding=6)
        paned.add(self.list_frame, weight=1)

        list_actions = ttk.Frame(self.list_frame)
        list_actions.pack(fill=tk.X, pady=(0, 6))

        self.btn_select_all = ttk.Button(list_actions, command=self._select_all_messages)
        self.btn_select_all.pack(side=tk.LEFT, padx=(0, 4))

        self.btn_clear_sel = ttk.Button(list_actions, command=self._clear_selection)
        self.btn_clear_sel.pack(side=tk.LEFT, padx=(0, 4))

        self.btn_copy_sel = ttk.Button(list_actions, command=self._copy_selected_messages)
        self.btn_copy_sel.pack(side=tk.LEFT, padx=(0, 4))

        self.btn_move_sel = ttk.Button(list_actions, command=self._move_selected_messages)
        self.btn_move_sel.pack(side=tk.LEFT, padx=(0, 4))

        self.btn_close_sel = ttk.Button(list_actions, command=self._remove_selected_messages)
        self.btn_close_sel.pack(side=tk.RIGHT)

        search_frame = ttk.Frame(self.list_frame)
        search_frame.pack(fill=tk.X, pady=(0, 6))
        self.search_label = ttk.Label(search_frame)
        self.search_label.pack(side=tk.LEFT, padx=(0, 6))
        self.search_entry = ttk.Entry(search_frame, textvariable=self.search_var)
        self.search_entry.pack(side=tk.LEFT, fill=tk.X, expand=True)
        self.search_settings_btn = ttk.Button(
            search_frame, command=self._open_search_settings
        )
        self.search_settings_btn.pack(side=tk.LEFT, padx=(6, 0))

        list_inner = ttk.Frame(self.list_frame)
        list_inner.pack(fill=tk.BOTH, expand=True)

        self.message_listbox = tk.Listbox(
            list_inner, exportselection=False, selectmode=tk.EXTENDED
        )
        list_scroll = ttk.Scrollbar(
            list_inner, orient=tk.VERTICAL, command=self.message_listbox.yview
        )
        self.message_listbox.configure(yscrollcommand=list_scroll.set)
        self.message_listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        list_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.message_listbox.bind("<<ListboxSelect>>", self._on_message_selected)
        self.message_listbox.bind("<Control-a>", lambda _e: self._select_all_messages())
        self.message_listbox.bind("<Control-A>", lambda _e: self._select_all_messages())

        # Right pane: headers, actions, and body
        self.details_frame = ttk.LabelFrame(paned, padding=6)
        paned.add(self.details_frame, weight=2)

        top_bar = ttk.Frame(self.details_frame)
        top_bar.pack(fill=tk.X, pady=(0, 6))

        self.summary_label = ttk.Label(top_bar, justify=tk.LEFT)
        self.summary_label.pack(side=tk.LEFT, fill=tk.X, expand=True)

        self.message_status_label = ttk.Label(self.details_frame, anchor=tk.W)
        self.message_status_label.pack(fill=tk.X, pady=(0, 6))

        right_buttons = ttk.Frame(top_bar)
        right_buttons.pack(side=tk.RIGHT, anchor=tk.N)

        self.attachments_btn = ttk.Button(
            right_buttons, command=self._open_attachments_dialog, state=tk.DISABLED
        )
        self.attachments_btn.pack(side=tk.LEFT, padx=(0, 4))

        self.images_btn = ttk.Button(
            right_buttons, command=self._open_image_actions_menu_from_button, state=tk.DISABLED
        )
        self.images_btn.pack(side=tk.LEFT, padx=(0, 4))

        self.browser_btn = ttk.Button(
            right_buttons, command=self._open_in_browser, state=tk.DISABLED
        )
        self.browser_btn.pack(side=tk.LEFT, padx=(0, 4))

        self.save_html_btn = ttk.Button(
            right_buttons, command=self._save_html, state=tk.DISABLED
        )
        self.save_html_btn.pack(side=tk.LEFT, padx=(0, 4))

        self.html_check = ttk.Checkbutton(
            right_buttons,
            variable=self.show_html_var,
            command=self._refresh_body_view,
        )
        self.html_check.pack(side=tk.LEFT)

        # Editable headers table
        self.headers_frame = ttk.LabelFrame(self.details_frame, padding=4)
        self.headers_frame.pack(fill=tk.X, pady=(0, 6))

        self.headers_tree = ttk.Treeview(
            self.headers_frame, columns=("field", "value"), show="headings", height=6
        )
        self.headers_tree.column("field", width=130, minwidth=90, stretch=False)
        self.headers_tree.column("value", width=500, minwidth=200, stretch=True)
        headers_scroll = ttk.Scrollbar(
            self.headers_frame, orient=tk.VERTICAL, command=self.headers_tree.yview
        )
        self.headers_tree.configure(yscrollcommand=headers_scroll.set)
        self.headers_tree.pack(side=tk.LEFT, fill=tk.X, expand=True)
        headers_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.headers_tree.bind("<Double-1>", self._edit_header_cell)

        # Message body + editing controls
        self.body_frame = ttk.LabelFrame(self.details_frame, padding=4)
        self.body_frame.pack(fill=tk.BOTH, expand=True)

        body_toolbar = ttk.Frame(self.body_frame)
        body_toolbar.pack(fill=tk.X, pady=(0, 4))

        self.apply_body_btn = ttk.Button(
            body_toolbar, command=self._apply_body_changes, state=tk.DISABLED
        )
        self.apply_body_btn.pack(side=tk.LEFT, padx=(0, 4))

        self.cancel_body_btn = ttk.Button(
            body_toolbar, command=self._cancel_body_changes, state=tk.DISABLED
        )
        self.cancel_body_btn.pack(side=tk.LEFT)

        body_inner = ttk.Frame(self.body_frame)
        body_inner.pack(fill=tk.BOTH, expand=True)

        self.body_text = tk.Text(
            body_inner, wrap=tk.WORD, state=tk.DISABLED, padx=8, pady=8, undo=True
        )
        self._init_text_tags()

        body_scroll = ttk.Scrollbar(
            body_inner, orient=tk.VERTICAL, command=self.body_text.yview
        )
        self.body_text.configure(yscrollcommand=body_scroll.set)
        self.body_text.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        body_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.body_text.bind("<Button-3>", self._on_body_right_click)

        self.search_var.trace_add("write", self._filter_messages)
        self._apply_colors()
        self._apply_button_icons()
        self._apply_translations()

    def _apply_colors(self):
        """Applies the application's color theme to ttk and classic tk widgets."""
        bg, panel, accent, accent_dark = "#eef2f8", "#ffffff", "#2f6db5", "#244f86"
        style = ttk.Style(self.root)
        style.theme_use("clam")
        self.root.configure(background=bg)

        style.configure(".", background=bg, foreground="#1f2933")
        style.configure("TFrame", background=bg)
        style.configure("TLabel", background=bg, foreground="#1f2933")
        style.configure(
            "TLabelframe", background=bg, bordercolor="#b7c4d8", relief="solid"
        )
        style.configure(
            "TLabelframe.Label", background=bg, foreground=accent_dark,
            font=("TkDefaultFont", 9, "bold"),
        )
        style.configure(
            "TButton", background="#dce6f5", foreground="#1f2933",
            bordercolor="#9fb3d1", padding=(8, 3),
        )
        style.map(
            "TButton",
            background=[("disabled", "#e6e9ee"), ("pressed", accent_dark),
                        ("active", accent)],
            foreground=[("disabled", "#9aa5b1"), ("pressed", "#ffffff"),
                        ("active", "#ffffff")],
        )
        style.configure("TCheckbutton", background=bg)
        style.configure("TRadiobutton", background=bg)
        style.configure("TEntry", fieldbackground=panel)
        style.configure(
            "Treeview", background=panel, fieldbackground=panel, rowheight=22
        )
        style.configure(
            "Treeview.Heading", background=accent, foreground="#ffffff",
            font=("TkDefaultFont", 9, "bold"),
        )
        style.map(
            "Treeview",
            background=[("selected", accent)],
            foreground=[("selected", "#ffffff")],
        )
        style.map("Treeview.Heading", background=[("active", accent_dark)])

        self.message_listbox.config(
            background=panel, selectbackground=accent, selectforeground="#ffffff",
            highlightbackground="#b7c4d8", highlightcolor=accent, relief=tk.FLAT,
        )
        self.body_text.config(selectbackground=accent, selectforeground="#ffffff")
        self.status_label.config(foreground=accent_dark)

    def _apply_button_icons(self):
        """Draws all 16x16 button icons as PhotoImages and attaches them to the buttons."""
        size = 16

        def new_icon():
            return tk.PhotoImage(width=size, height=size)

        def px(img, x, y, color):
            if 0 <= x < size and 0 <= y < size:
                img.put(color, to=(x, y))

        def rect(img, x0, y0, x1, y1, color, fill=True):
            if fill:
                img.put(color, to=(x0, y0, x1 + 1, y1 + 1))
                return
            img.put(color, to=(x0, y0, x1 + 1, y0 + 1))
            img.put(color, to=(x0, y1, x1 + 1, y1 + 1))
            img.put(color, to=(x0, y0, x0 + 1, y1 + 1))
            img.put(color, to=(x1, y0, x1 + 1, y1 + 1))

        def line(img, x0, y0, x1, y1, color, thick=False):
            steps = max(abs(x1 - x0), abs(y1 - y0), 1)
            for i in range(steps + 1):
                x = round(x0 + (x1 - x0) * i / steps)
                y = round(y0 + (y1 - y0) * i / steps)
                px(img, x, y, color)
                if thick:
                    px(img, x + 1, y, color)

        def circle(img, cx, cy, r, color):
            for y in range(size):
                for x in range(size):
                    if abs(((x - cx) ** 2 + (y - cy) ** 2) ** 0.5 - r) < 0.7:
                        px(img, x, y, color)

        def page():
            img = new_icon()
            rect(img, 3, 1, 12, 14, "#ffffff")
            rect(img, 3, 1, 12, 14, "#4a6fa5", fill=False)
            for y in (5, 7, 9, 11):
                line(img, 5, y, 10, y, "#9aaecb")
            return img

        def folder():
            img = new_icon()
            rect(img, 1, 3, 6, 5, "#d9a21b")
            rect(img, 1, 5, 14, 13, "#f2bf3d")
            rect(img, 1, 5, 14, 13, "#b8860b", fill=False)
            return img

        def save(color="#2f6db5"):
            img = new_icon()
            rect(img, 2, 2, 13, 13, color)
            rect(img, 4, 2, 11, 6, "#ffffff")
            rect(img, 9, 3, 10, 5, color)
            rect(img, 4, 9, 11, 13, "#dfe7f2")
            return img

        def search():
            img = new_icon()
            circle(img, 6, 6, 4, "#2f6db5")
            circle(img, 6, 6, 3, "#2f6db5")
            line(img, 9, 9, 14, 14, "#444444", thick=True)
            return img

        def check(color="#2e9d3b"):
            img = new_icon()
            line(img, 2, 8, 6, 12, color, thick=True)
            line(img, 6, 12, 13, 3, color, thick=True)
            return img

        def cross(color="#c0392b"):
            img = new_icon()
            line(img, 3, 3, 12, 12, color, thick=True)
            line(img, 12, 3, 3, 12, color, thick=True)
            return img

        def copy():
            img = new_icon()
            rect(img, 2, 1, 9, 10, "#ffffff")
            rect(img, 2, 1, 9, 10, "#4a6fa5", fill=False)
            rect(img, 6, 5, 13, 14, "#ffffff")
            rect(img, 6, 5, 13, 14, "#4a6fa5", fill=False)
            return img

        def move():
            img = new_icon()
            line(img, 1, 8, 13, 8, "#2f6db5", thick=True)
            line(img, 14, 8, 9, 3, "#2f6db5", thick=True)
            line(img, 14, 8, 9, 13, "#2f6db5", thick=True)
            return img

        def select_all():
            img = new_icon()
            rect(img, 2, 2, 13, 13, "#4a6fa5", fill=False)
            line(img, 4, 8, 7, 11, "#2e9d3b", thick=True)
            line(img, 7, 11, 11, 4, "#2e9d3b", thick=True)
            return img

        def globe():
            img = new_icon()
            circle(img, 8, 8, 6, "#2f6db5")
            circle(img, 8, 8, 3, "#2f6db5")
            line(img, 2, 8, 14, 8, "#2f6db5")
            line(img, 8, 2, 8, 14, "#2f6db5")
            return img

        def plus():
            img = new_icon()
            line(img, 8, 2, 8, 13, "#2e9d3b", thick=True)
            line(img, 2, 8, 13, 8, "#2e9d3b", thick=True)
            return img

        def trash():
            img = new_icon()
            rect(img, 3, 3, 12, 4, "#777777")
            rect(img, 6, 1, 9, 2, "#777777")
            rect(img, 4, 5, 11, 14, "#c0392b")
            for x in (6, 8, 9):
                line(img, x, 6, x, 13, "#ffffff")
            return img

        def person():
            img = new_icon()
            circle(img, 8, 5, 2, "#4a6fa5")
            rect(img, 7, 4, 9, 6, "#4a6fa5")
            rect(img, 3, 10, 12, 14, "#4a6fa5")
            rect(img, 5, 9, 10, 9, "#4a6fa5")
            return img

        def mail():
            img = new_icon()
            rect(img, 1, 3, 14, 12, "#ffffff")
            rect(img, 1, 3, 14, 12, "#4a6fa5", fill=False)
            line(img, 1, 3, 7, 8, "#4a6fa5")
            line(img, 14, 3, 8, 8, "#4a6fa5")
            return img

        def clip():
            img = new_icon()
            line(img, 5, 12, 5, 4, "#777777")
            line(img, 5, 4, 7, 2, "#777777")
            line(img, 7, 2, 10, 2, "#777777")
            line(img, 10, 2, 12, 4, "#777777")
            line(img, 12, 4, 12, 12, "#777777")
            line(img, 12, 12, 10, 14, "#777777")
            line(img, 10, 14, 8, 14, "#777777")
            line(img, 8, 14, 8, 6, "#777777")
            return img

        def refresh():
            img = new_icon()
            circle(img, 8, 8, 5, "#2f6db5")
            rect(img, 8, 2, 14, 6, "#eef2f8")
            line(img, 8, 1, 12, 4, "#2f6db5", thick=True)
            line(img, 8, 7, 12, 4, "#2f6db5", thick=True)
            return img

        self._icons = {
            "person": person(),
            "mail": mail(),
            "clip": clip(),
            "refresh": refresh(),
            "plus": plus(),
            "trash": trash(),
            "page": page(),
            "folder": folder(),
            "save": save(),
            "save_all": save("#d9822b"),
            "search": search(),
            "check": check(),
            "cross": cross(),
            "cross_gray": cross("#777777"),
            "copy": copy(),
            "move": move(),
            "select_all": select_all(),
            "globe": globe(),
        }
        assignments = (
            (self.btn_open_files, "page"),
            (self.btn_open_folder, "folder"),
            (self.save_one_btn, "save"),
            (self.save_all_btn, "save_all"),
            (self.lang_btn, "globe"),
            (self.search_settings_btn, "search"),
            (self.btn_select_all, "select_all"),
            (self.btn_clear_sel, "cross_gray"),
            (self.btn_copy_sel, "copy"),
            (self.btn_move_sel, "move"),
            (self.btn_close_sel, "cross"),
            (self.attachments_btn, "page"),
            (self.images_btn, "folder"),
            (self.browser_btn, "globe"),
            (self.apply_body_btn, "check"),
            (self.cancel_body_btn, "cross"),
            (self.search_label, "search"),
            (self.html_check, "globe"),
        )
        for button, name in assignments:
            button.config(image=self._icons[name], compound=tk.LEFT)

    def _init_text_tags(self):
        self.body_text.tag_configure("bold", font=("TkDefaultFont", 10, "bold"))
        self.body_text.tag_configure("italic", font=("TkDefaultFont", 10, "italic"))
        self.body_text.tag_configure("underline", underline=True)
        self.body_text.tag_configure("h1", font=("TkDefaultFont", 14, "bold"), spacing3=4)
        self.body_text.tag_configure("h2", font=("TkDefaultFont", 12, "bold"), spacing3=3)
        self.body_text.tag_configure("quote", lmargin1=20, lmargin2=20, foreground="#555555")
        self.body_text.tag_configure("code", font=("TkFixedFont", 9), background="#f0f0f0")
        self.body_text.tag_configure("hr", foreground="#aaaaaa")

    def _selected_indexes(self):
        return [self._visible_indexes[row] for row in self.message_listbox.curselection()]

    def _select_all_messages(self):
        if self._visible_indexes:
            self.message_listbox.selection_set(0, tk.END)
            self._on_message_selected()
        return "break"

    def _clear_selection(self):
        self.message_listbox.selection_clear(0, tk.END)
        self._on_message_selected()

    def _copy_selected_messages(self):
        indexes = self._selected_indexes()
        if not indexes:
            return

        out_dir = filedialog.askdirectory(
            title=self.tr("dlg_copy_sel", n=len(indexes))
        )
        if not out_dir:
            return

        out_path = Path(out_dir)
        copied_count = 0
        try:
            for idx in indexes:
                item = self.messages[idx]
                src = item["path"]
                base_name = f"{src.stem}_edited.eml" if item["edited"] else src.name
                dest = self._unique_dest_path(out_path, base_name)
                if item["edited"]:
                    with open(dest, "wb") as f:
                        f.write(item["message"].as_bytes(policy=policy.default))
                else:
                    shutil.copy2(src, dest)
                copied_count += 1

            messagebox.showinfo(
                self.tr("msg_saved_title"),
                self.tr("msg_copied", n=copied_count, folder=out_dir),
            )
        except (OSError, shutil.Error) as err:
            messagebox.showerror(
                self.tr("msg_err_title"), self.tr("msg_save_err", err=err)
            )

    def _move_selected_messages(self):
        indexes = self._selected_indexes()
        if not indexes:
            return

        out_dir = filedialog.askdirectory(
            title=self.tr("dlg_move_sel", n=len(indexes))
        )
        if not out_dir:
            return

        out_path = Path(out_dir)
        moved_count = 0
        processed_indexes = []
        try:
            for idx in indexes:
                item = self.messages[idx]
                src = item["path"]
                base_name = f"{src.stem}_edited.eml" if item["edited"] else src.name
                dest = self._unique_dest_path(out_path, base_name)
                if item["edited"]:
                    with open(dest, "wb") as f:
                        f.write(item["message"].as_bytes(policy=policy.default))
                    if src.exists() and src.resolve() != dest.resolve():
                        src.unlink()
                else:
                    shutil.move(str(src), str(dest))

                item["path"] = dest
                item["edited"] = False
                processed_indexes.append(idx)
                moved_count += 1

            for idx in sorted(processed_indexes, reverse=True):
                del self.messages[idx]

            self._refresh_list_labels()
            self._update_edited_counter()
            self._on_message_selected()
            messagebox.showinfo(
                self.tr("msg_saved_title"),
                self.tr("msg_moved", n=moved_count, folder=out_dir),
            )
        except (OSError, shutil.Error) as err:
            if processed_indexes:
                for idx in sorted(processed_indexes, reverse=True):
                    del self.messages[idx]
                self._refresh_list_labels()
                self._update_edited_counter()
                self._on_message_selected()
            messagebox.showerror(
                self.tr("msg_err_title"), self.tr("msg_save_err", err=err)
            )

    def _remove_selected_messages(self):
        indexes = self._selected_indexes()
        if not indexes:
            return
        first_row = self.message_listbox.curselection()[0]
        self.message_listbox.selection_clear(0, tk.END)
        for idx in sorted(indexes, reverse=True):
            del self.messages[idx]
        self._refresh_list_labels()
        self._update_edited_counter()
        if self._visible_indexes:
            self.message_listbox.selection_set(min(first_row, len(self._visible_indexes) - 1))
        self._on_message_selected()

    def select_files(self):
        paths = filedialog.askopenfilenames(
            title=self.tr("dlg_open_files"),
            filetypes=[(self.tr("ft_eml"), "*.eml"), (self.tr("ft_all"), "*.*")],
        )
        if paths:
            self._load_paths([Path(p) for p in paths], append=False)

    def select_folder(self):
        folder = filedialog.askdirectory(title=self.tr("dlg_open_folder"))
        if folder:
            paths = sorted(Path(folder).glob("*.eml"))
            if not paths:
                messagebox.showinfo(
                    self.tr("msg_no_files_title"), self.tr("msg_no_files_body")
                )
                return
            self._load_paths(paths, append=False)

    def _load_paths(self, paths, append=False):
        total_to_load = len(paths)
        if not append:
            self.message_listbox.selection_clear(0, tk.END)
            self.messages.clear()
            self._update_loaded_counter()
        self._update_loading_counter(0, total_to_load)
        self.root.update_idletasks()

        known_paths = {
            os.path.normcase(os.path.abspath(str(item["path"])))
            for item in self.messages
        }
        first_new_index = len(self.messages)

        for processed, path in enumerate(paths, start=1):
            norm = os.path.normcase(os.path.abspath(str(path)))
            if norm not in known_paths:
                try:
                    with open(path, "rb") as f:
                        msg = BytesParser(policy=policy.default).parse(f)
                    self.messages.append({"path": path, "message": msg, "edited": False})
                    known_paths.add(norm)
                except Exception as e:
                    messagebox.showerror(
                        self.tr("msg_err_title"),
                        self.tr("msg_err_read", name=path.name, err=e),
                    )
            if processed % 50 == 0 or processed == total_to_load:
                self._update_loading_counter(processed, total_to_load)
                self.root.update_idletasks()

        self._refresh_list_labels()
        self._update_edited_counter()
        if not append and self._visible_indexes:
            self.message_listbox.selection_set(0)
        elif append:
            new_row = next(
                (row for row, idx in enumerate(self._visible_indexes) if idx >= first_new_index),
                None,
            )
            if new_row is not None:
                self.message_listbox.selection_clear(0, tk.END)
                self.message_listbox.selection_set(new_row)
                self.message_listbox.see(new_row)
        self._on_message_selected()

    def _filter_messages(self, *_args):
        selected = self._selected_indexes()
        self._refresh_list_labels()
        if not self._selected_indexes() and self._visible_indexes:
            self.message_listbox.selection_set(0)
            self.message_listbox.see(0)
            self._on_message_selected()
        elif selected != self._selected_indexes():
            self._on_message_selected()

    def _open_search_settings(self):
        dialog = tk.Toplevel(self.root)
        dialog.title(self.tr("dlg_search_settings"))
        dialog.transient(self.root)
        dialog.grab_set()
        frame = ttk.Frame(dialog, padding=10)
        frame.pack(fill=tk.BOTH, expand=True)
        ttk.Label(frame, text=self.tr("search_settings_hint")).pack(anchor=tk.W)
        fields = {}
        terms = {}
        field_icons = {
            "subject": "page", "sender": "person", "to": "mail", "cc": "copy",
            "body": "page", "attachments": "clip", "filename": "folder",
        }
        for field in ("subject", "sender", "to", "cc", "body", "attachments", "filename"):
            row = ttk.Frame(frame)
            row.pack(fill=tk.X, pady=2)
            var = tk.BooleanVar(master=dialog, value=field in self.search_fields)
            fields[field] = var
            ttk.Checkbutton(
                row, text=self.tr(f"search_{field}"), variable=var,
                command=lambda name=field: field_changed(name),
                image=self._icons[field_icons[field]], compound=tk.LEFT,
            ).pack(side=tk.LEFT)
            terms[field] = tk.StringVar(master=dialog, value=self.advanced_search.get(field, ""))
            ttk.Entry(row, textvariable=terms[field], width=30).pack(
                side=tk.RIGHT, fill=tk.X, expand=True, padx=(10, 0)
            )

        mode = tk.StringVar(master=dialog, value=self.advanced_search_mode)
        live = tk.BooleanVar(master=dialog, value=self.search_live_update)
        updating = False
        ttk.Label(frame, text=self.tr("search_match_mode")).pack(anchor=tk.W, pady=(8, 0))
        mode_row = ttk.Frame(frame)
        mode_row.pack(fill=tk.X)
        for value in ("all", "any"):
            ttk.Radiobutton(
                mode_row, text=self.tr(f"search_match_{value}"), variable=mode, value=value
            ).pack(side=tk.LEFT, padx=(0, 10))

        def apply(close=True):
            selected = {field for field, var in fields.items() if var.get()}
            if not selected:
                messagebox.showwarning(
                    self.tr("search_none_title"),
                    self.tr("search_none_body"),
                    parent=dialog,
                )
                return False
            self.search_fields = selected
            self.advanced_search = {
                field: var.get().strip() for field, var in terms.items() if var.get().strip()
            }
            self.advanced_search_mode = mode.get()
            self._filter_messages()
            if close:
                dialog.destroy()
            return True

        def refresh_live(*_args):
            if live.get() and not updating:
                apply(close=False)

        def field_changed(field):
            if live.get() and not any(var.get() for var in fields.values()):
                fields[field].set(True)
                messagebox.showwarning(
                    self.tr("search_none_title"),
                    self.tr("search_none_body"),
                    parent=dialog,
                )
                return
            refresh_live()

        def toggle_live():
            if live.get() and not apply(close=False):
                live.set(False)
            self.search_live_update = live.get()
            cancel_button.config(
                text=self.tr("btn_close") if live.get() else self.tr("search_cancel")
            )

        def clear_terms():
            nonlocal updating
            updating = True
            try:
                for var in terms.values():
                    var.set("")
            finally:
                updating = False
            refresh_live()

        for var in terms.values():
            var.trace_add("write", refresh_live)
        mode.trace_add("write", refresh_live)

        buttons = ttk.Frame(frame)
        buttons.pack(fill=tk.X, pady=(8, 0))
        ttk.Button(
            buttons, text=self.tr("search_apply"), command=apply,
            image=self._icons["check"], compound=tk.LEFT,
        ).pack(side=tk.LEFT, padx=(0, 6))
        cancel_button = ttk.Button(
            buttons,
            text=self.tr("btn_close") if live.get() else self.tr("search_cancel"),
            command=dialog.destroy,
            image=self._icons["cross_gray"],
            compound=tk.LEFT,
        )
        cancel_button.pack(side=tk.LEFT)
        ttk.Button(
            buttons,
            text=self.tr("search_clear_terms"),
            command=clear_terms,
            image=self._icons["trash"],
            compound=tk.LEFT,
        ).pack(side=tk.LEFT, padx=(6, 0))
        ttk.Checkbutton(
            buttons,
            text=self.tr("search_update"),
            variable=live,
            command=toggle_live,
            image=self._icons["refresh"],
            compound=tk.LEFT,
        ).pack(side=tk.LEFT, padx=(6, 0))

    def _matches_search(self, item, query, fields=None):
        if fields is None:
            fields = self.search_fields
        msg = item["message"]
        for field, header in (
            ("subject", "Subject"), ("sender", "From"), ("to", "To"), ("cc", "Cc")
        ):
            if field in fields:
                values = msg.get_all(header, [])
                if not values and field == "subject":
                    values = [self.tr("no_subject")]
                elif not values and field == "sender":
                    values = [self.tr("unknown_sender")]
                if any(query in str(value).casefold() for value in values):
                    return True
        if "filename" in fields and query in item["path"].name.casefold():
            return True
        if "attachments" in fields:
            for part in msg.walk():
                if part.is_multipart():
                    continue
                filename = part.get_filename()
                if filename and query in str(filename).casefold():
                    return True
                content_type = part.get_content_type()
                if content_type in ("application/x-uuencode", "text/x-uuencode"):
                    try:
                        raw = part.get_content()
                    except (LookupError, UnicodeDecodeError, ValueError, TypeError, KeyError, AttributeError):
                        raw = part.get_payload(decode=True)
                    if isinstance(raw, bytes):
                        raw = raw.decode("latin1", errors="replace")
                    if isinstance(raw, str):
                        _, uu_items = decode_uuencode_blocks(raw)
                        if any(query in att["filename"].casefold() for att in uu_items):
                            return True
                    if content_type == "text/plain":
                        try:
                            text = part.get_content()
                        except (LookupError, UnicodeDecodeError, ValueError, TypeError, KeyError, AttributeError):
                            payload = part.get_payload(decode=True)
                            if isinstance(payload, bytes):
                                charset = part.get_content_charset() or "utf-8"
                                try:
                                    text = payload.decode(charset, errors="replace")
                                except LookupError:
                                    text = payload.decode("utf-8", errors="replace")
                            else:
                                text = payload
                        if isinstance(text, str) and "begin " in text:
                            _, uu_items = decode_uuencode_blocks(text)
                            if any(query in att["filename"].casefold() for att in uu_items):
                                return True
        if "body" in fields:
            for part_index, part in enumerate(msg.walk()):
                if (part.is_multipart() or part.get_filename()
                        or part.get_content_disposition() == "attachment"):
                    continue
                content_type = part.get_content_type()
                if content_type not in ("text/plain", "text/html"):
                    continue
                try:
                    content = part.get_content()
                except (LookupError, UnicodeDecodeError, ValueError, TypeError, KeyError, AttributeError):
                    payload = part.get_payload(decode=True)
                    if isinstance(payload, bytes):
                        charset = part.get_content_charset() or "utf-8"
                        try:
                            content = payload.decode(charset, errors="replace")
                        except LookupError:
                            content = payload.decode("utf-8", errors="replace")
                    else:
                        content = payload
                if not isinstance(content, str):
                    continue
                if content_type == "text/html":
                    stripper = HTMLStripper()
                    stripper.feed(content)
                    content = stripper.get_text()
                elif "begin " in content:
                    content, _ = decode_uuencode_blocks(content)
                if query in content.casefold():
                    return True
        return False

    def _has_attachments(self, item):
        """Cached check, recomputed only when the message object is replaced."""
        msg = item["message"]
        cached = item.get("_att_cache")
        if cached and cached[0] is msg:
            return cached[1]
        result = bool(self._extract_attachments_from_message(msg))
        item["_att_cache"] = (msg, result)
        return result

    def _refresh_list_labels(self):
        selected = set(self._selected_indexes())
        self.message_listbox.delete(0, tk.END)
        self._visible_indexes = []
        query = self.search_var.get().strip().casefold()
        advanced = {
            field: value.casefold() for field, value in self.advanced_search.items()
        }
        for idx, item in enumerate(self.messages):
            msg = item["message"]
            mark = "* " if item["edited"] else ""
            has_att = self._has_attachments(item)
            if has_att:
                mark += "◈ "
            subject = msg.get("Subject", self.tr("no_subject"))
            sender = msg.get("From", self.tr("unknown_sender"))
            if query and not self._matches_search(item, query):
                continue
            matches = (
                self._matches_search(item, term, {field})
                for field, term in advanced.items()
            )
            if advanced and not (
                all(matches) if self.advanced_search_mode == "all" else any(matches)
            ):
                continue
            row = len(self._visible_indexes)
            self._visible_indexes.append(idx)
            self.message_listbox.insert(tk.END, f"{mark}{subject}  —  [{sender}]")
            if item["edited"]:
                self.message_listbox.itemconfig(row, foreground="#c05600")
            elif has_att:
                self.message_listbox.itemconfig(row, foreground="#0b7a75")
            if idx in selected:
                self.message_listbox.selection_set(row)

    def _update_edited_counter(self):
        edited_count = sum(1 for item in self.messages if item["edited"])
        if edited_count > 0:
            self.save_all_btn.config(
                text=self.tr("btn_save_edited_n", n=edited_count), state=tk.NORMAL
            )
        else:
            self.save_all_btn.config(
                text=self.tr("btn_save_edited"), state=tk.DISABLED
            )

    def _extract_attachments_from_message(self, msg, message_index=None):
        """Returns all MIME and UUencode attachments for a single EmailMessage."""
        attachments = []
        for part_index, part in enumerate(msg.walk()):
            if part.is_multipart():
                continue
            ctype = part.get_content_type()
            filename = part.get_filename()

            if ctype in ("application/x-uuencode", "text/x-uuencode"):
                raw = part.get_content()
                if isinstance(raw, bytes):
                    raw = raw.decode("latin1", errors="replace")
                _, uu_items = decode_uuencode_blocks(raw)
                if uu_items:
                    for att in uu_items:
                        att["part_index"] = part_index
                        if message_index is not None:
                            att["message_index"] = message_index
                    attachments.extend(uu_items)
                    continue

            if part.get_content_disposition() == "attachment" or filename:
                attachments.append(
                    {
                        "filename": filename or "unnamed_attachment.bin",
                        "data": part.get_payload(decode=True) or b"",
                        "source": "MIME",
                        "part_index": part_index,
                        **({"message_index": message_index} if message_index is not None else {}),
                    }
                )
                continue

            if ctype == "text/plain":
                content = part.get_content()
                if isinstance(content, str) and "begin " in content:
                    _, uu_items = decode_uuencode_blocks(content)
                    for att in uu_items:
                        att["part_index"] = part_index
                        if message_index is not None:
                            att["message_index"] = message_index
                    attachments.extend(uu_items)

        return attachments

    def _update_loaded_counter(self):
        self.status_label.config(text=self.tr("status_count", total=len(self.messages)))

    def _update_loading_counter(self, processed, total):
        self.status_label.config(
            text=self.tr(
                "status_loading",
                processed=processed,
                total=total,
            )
        )

    def _on_message_selected(self, _event=None):
        indexes = self._selected_indexes()
        self._update_message_status(indexes)
        self._update_loaded_counter()

        if not indexes:
            self.current_attachments = []
            self.current_text = None
            self.current_html = None
            self.save_one_btn.config(state=tk.DISABLED)
            self.attachments_btn.config(
                text=self.tr("btn_show_att"), state=tk.DISABLED
            )
            self.images_btn.config(
                text=self.tr("btn_save_images", n=0), state=tk.DISABLED
            )
            self.browser_btn.config(state=tk.DISABLED)
            self.save_html_btn.config(state=tk.DISABLED)
            self.summary_label.config(text="")
            self.headers_tree.delete(*self.headers_tree.get_children())
            self._set_body_readonly_mode()
            self.body_text.config(state=tk.NORMAL)
            self.body_text.delete("1.0", tk.END)
            self.body_text.config(state=tk.DISABLED)
            return

        self.save_one_btn.config(state=tk.NORMAL)

        # Multi-selection (2 or more messages selected)
        if len(indexes) > 1:
            all_selected_attachments = []
            for idx in indexes:
                all_selected_attachments.extend(
                    self._extract_attachments_from_message(
                        self.messages[idx]["message"], message_index=idx
                    )
                )
            self.current_attachments = all_selected_attachments
            att_count = len(all_selected_attachments)

            self.attachments_btn.config(
                text=self.tr("btn_show_att_n", n=att_count),
                state=tk.NORMAL if att_count > 0 else tk.DISABLED,
            )
            self.images_btn.config(
                text=self.tr("btn_save_images", n=0), state=tk.DISABLED
            )
            self.browser_btn.config(state=tk.DISABLED)
            self.save_html_btn.config(state=tk.DISABLED)
            self._set_body_readonly_mode()

            self.summary_label.config(
                text=self.tr("lbl_multi_summary", count=len(indexes), att_count=att_count)
            )
            self.headers_tree.delete(*self.headers_tree.get_children())
            self.body_text.config(state=tk.NORMAL)
            self.body_text.delete("1.0", tk.END)
            self.body_text.config(state=tk.DISABLED)
            return

        # Single message selected
        item = self.messages[indexes[0]]
        path, msg = item["path"], item["message"]

        self._set_body_readonly_mode()

        self.headers_tree.delete(*self.headers_tree.get_children())
        for idx, (k, v) in enumerate(msg.items()):
            self.headers_tree.insert("", tk.END, iid=str(idx), values=(str(k), str(v)))

        self.current_attachments = []
        plain_parts = []
        html_parts = []
        inline_images = {}
        all_images = []

        for part_index, part in enumerate(msg.walk()):
            if part.is_multipart():
                continue

            ctype = part.get_content_type()
            filename = part.get_filename()

            content_id = str(part.get("Content-ID") or "").strip().strip("<>")
            if content_id and ctype.startswith("image/"):
                payload = part.get_payload(decode=True)
                if payload:
                    inline_images[content_id] = (ctype, payload)
            if ctype.startswith("image/") and not part.is_multipart():
                image_payload = part.get_payload(decode=True)
                if image_payload:
                    all_images.append((content_id, filename or "", image_payload))

            if ctype in ("application/x-uuencode", "text/x-uuencode"):
                raw = part.get_content()
                if isinstance(raw, bytes):
                    raw = raw.decode("latin1", errors="replace")
                _, uu_items = decode_uuencode_blocks(raw)
                if uu_items:
                    for att in uu_items:
                        att["part_index"] = part_index
                    self.current_attachments.extend(uu_items)
                    continue

            if part.get_content_disposition() == "attachment" or filename:
                self.current_attachments.append(
                    {
                        "filename": filename or "unnamed_attachment.bin",
                        "data": part.get_payload(decode=True) or b"",
                        "source": "MIME",
                        "part_index": part_index,
                    }
                )
                continue

            if ctype == "text/plain":
                content = part.get_content()
                if isinstance(content, str) and "begin " in content:
                    clean_text, uu_items = decode_uuencode_blocks(content)
                    for att in uu_items:
                        att["part_index"] = part_index
                    self.current_attachments.extend(uu_items)
                    plain_parts.append(clean_text)
                else:
                    plain_parts.append(content)
            elif ctype == "text/html":
                html_parts.append(part.get_content())

        self.current_text = "\n\n".join(p for p in plain_parts if p and p.strip()) or None
        self.current_html = "\n".join(h for h in html_parts if h and h.strip()) or None
        # Images not referenced by the HTML body are shown below the body
        html_lower = (self.current_html or "").casefold()
        self.current_extra_images = [
            (name, data)
            for cid, name, data in all_images
            if not (cid and f"cid:{cid}".casefold() in html_lower)
        ]
        if self.current_html and inline_images:
            self.current_html = self._embed_cid_images(self.current_html, inline_images)

        count = len(self.current_attachments)
        self.attachments_btn.config(
            text=self.tr("btn_show_att_n", n=count),
            state=tk.NORMAL,
        )
        image_count = len(re.findall(r"<img\b", self.current_html or "", re.I))
        image_count += len(getattr(self, "current_extra_images", None) or [])
        self.images_btn.config(
            text=self.tr("btn_save_images", n=image_count),
            state=tk.NORMAL if image_count > 0 else tk.DISABLED,
        )
        self.browser_btn.config(
            state=tk.NORMAL if self.current_html else tk.DISABLED
        )
        self.save_html_btn.config(
            state=tk.NORMAL if self.current_html else tk.DISABLED
        )

        edited_tag = " [EDITED]" if item["edited"] else ""
        self.summary_label.config(text=edited_tag.strip())
        self._refresh_body_view()
        # HTML messages open in the rendered view (with embedded images); plain text opens editable
        self.edit_body_var.set(not (self.current_html or self.current_extra_images))
        self._toggle_body_edit_mode()

    @staticmethod
    def _embed_cid_images(html, images):
        """Replaces cid: references with data: URIs so the viewer and browser can show them."""
        lowered = {key.casefold(): value for key, value in images.items()}

        def replace(match):
            found = lowered.get(unquote(match.group(1)).casefold())
            if not found:
                return match.group(0)
            ctype, data = found
            return f"data:{ctype};base64,{base64.b64encode(data).decode('ascii')}"

        return re.sub(r"cid:([^\"'\s>)]+)", replace, html, flags=re.IGNORECASE)

    def _edit_header_cell(self, event):
        indexes = self._selected_indexes()
        if len(indexes) != 1:
            return
        if self.headers_tree.identify_region(event.x, event.y) != "cell":
            return
        row_id = self.headers_tree.identify_row(event.y)
        col_id = self.headers_tree.identify_column(event.x)
        if not row_id or col_id != "#2":
            return

        msg_idx = indexes[0]
        item = self.messages[msg_idx]
        msg = item["message"]
        headers = list(msg.items())
        h_idx = int(row_id)
        if not 0 <= h_idx < len(headers):
            return

        field_name, old_val = headers[h_idx]
        field_str = str(field_name)

        bounds = self.headers_tree.bbox(row_id, col_id)
        if not bounds:
            return
        x, y, w, h = bounds

        entry = ttk.Entry(self.headers_tree)
        entry.place(x=x, y=y, width=w, height=h)
        entry.insert(0, str(old_val))
        entry.select_range(0, tk.END)
        entry.focus()

        def commit(_e=None):
            if not entry.winfo_exists():
                return "break"
            new_val = entry.get()
            entry.destroy()
            if new_val == str(old_val):
                return "break"

            updated = deepcopy(msg)
            try:
                probe = EmailMessage(policy=policy.default)
                probe[field_str] = new_val
                if not 0 <= h_idx < len(updated._headers):
                    raise ValueError("Header index is out of range")
                updated._headers[h_idx] = (field_name, new_val)
            except (TypeError, ValueError) as err:
                messagebox.showerror(
                    self.tr("msg_err_title"),
                    self.tr("msg_invalid_header", err=err),
                )
                return "break"

            item["message"] = updated
            item["edited"] = True
            self._refresh_list_labels()
            self._update_edited_counter()
            self._on_message_selected()
            return "break"

        entry.bind("<Return>", commit)
        entry.bind("<FocusOut>", commit)
        entry.bind("<Escape>", lambda _e: entry.destroy())

    def _set_body_readonly_mode(self):
        self.edit_body_var.set(False)
        self.search_entry.config(state=tk.NORMAL)
        self.search_settings_btn.config(state=tk.NORMAL)
        self.body_text.config(state=tk.DISABLED, background="SystemWindow")
        self.apply_body_btn.config(state=tk.DISABLED)
        self.cancel_body_btn.config(state=tk.DISABLED)

    def _on_body_right_click(self, event):
        if self.edit_body_var.get() or len(self._selected_indexes()) != 1:
            return
        index = self.body_text.index(f"@{event.x},{event.y}")
        bbox = self.body_text.bbox(index)
        on_image = bool(
            bbox
            and bbox[0] <= event.x <= bbox[0] + bbox[2]
            and bbox[1] <= event.y <= bbox[1] + bbox[3]
        )
        ordinal = (
            next(
                (
                    int(tag[4:])
                    for tag in self.body_text.tag_names(index)
                    if re.fullmatch(r"img_\d+", tag)
                ),
                None,
            )
            if on_image
            else None
        )
        self._show_image_actions_menu(event.x_root, event.y_root, ordinal)

    def _open_image_actions_menu_from_button(self):
        bbox = self.images_btn.winfo_rootx(), self.images_btn.winfo_rooty()
        self._show_image_actions_menu(
            bbox[0],
            bbox[1] + self.images_btn.winfo_height(),
            None,
        )

    def _show_image_actions_menu(self, x_root, y_root, ordinal=None):
        has_remote = bool(
            self.current_html
            and re.search(r"""<img\b[^>]*\bsrc\s*=\s*["']?https?://""", self.current_html, re.I)
        )
        has_images = bool(
            re.search(r"<img\b", self.current_html or "", re.I) or self.current_extra_images
        )
        menu = tk.Menu(self.root, tearoff=0)
        if ordinal is not None:
            menu.add_command(
                label=self.tr("menu_image_source"),
                command=lambda: self._show_image_source(ordinal),
            )
            menu.add_command(
                label=self.tr("menu_replace_image_folder"),
                command=lambda: self._replace_inline_image(ordinal, from_folder=True),
            )
            menu.add_command(
                label=self.tr("menu_link_image_folder"),
                command=lambda: self._replace_inline_image(ordinal, link=True),
            )
            menu.add_command(
                label=self.tr("menu_replace_image_url"),
                command=lambda: self._replace_inline_image(ordinal),
            )
        if has_remote:
            menu.add_command(
                label=self.tr("menu_download_images"),
                command=self._download_remote_images,
            )
            menu.add_command(
                label=self.tr("menu_download_images_folder"),
                command=lambda: self._download_remote_images(to_folder=True),
            )
        if has_images:
            menu.add_command(
                label=self.tr("menu_save_images"),
                command=self._save_images_to_folder,
            )
        menu.add_command(
            label=self.tr("menu_add_folder_images"),
            command=self._add_folder_images,
        )
        menu.add_command(
            label=self.tr("menu_link_folder_images"),
            command=lambda: self._add_folder_images(link=True),
        )
        try:
            menu.tk_popup(x_root, y_root)
        finally:
            menu.grab_release()

    def _show_image_source(self, ordinal):
        indexes = self._selected_indexes()
        if len(indexes) != 1:
            return
        message = self.messages[indexes[0]]["message"]
        img_re = re.compile(r"<img\b[^>]*>", re.IGNORECASE)
        parts = list(message.walk())
        remaining = ordinal
        tag_text = None
        for part in parts:
            if (
                part.is_multipart()
                or part.get_content_type() != "text/html"
                or part.get_content_disposition() == "attachment"
                or part.get_filename()
            ):
                continue
            tags = list(img_re.finditer(part.get_content()))
            if remaining < len(tags):
                tag_text = tags[remaining].group(0)
                break
            remaining -= len(tags)
        if tag_text is None:
            return

        src_match = re.search(r"""\bsrc\s*=\s*(["'])(.*?)\1""", tag_text, re.I | re.DOTALL)
        src = src_match.group(2).strip() if src_match else ""
        lines = []
        full_source = src
        if src.lower().startswith("cid:"):
            cid = unquote(src[4:]).strip().casefold()
            lines.append(self.tr("img_src_cid", cid=src[4:]))
            for part in parts:
                if str(part.get("Content-ID") or "").strip("<> ").casefold() == cid:
                    data = part.get_payload(decode=True) or b""
                    lines.append(
                        self.tr("img_src_part", ctype=part.get_content_type(), size=len(data))
                    )
                    break
        elif src.lower().startswith("data:"):
            header = src.split(",", 1)[0]
            lines.append(self.tr("img_src_data", header=header, size=len(src)))
            full_source = src
        elif src:
            lines.append(self.tr("img_src_url"))
        else:
            lines.append(self.tr("img_src_none"))
        lines.append("")
        lines.append(src if not src.lower().startswith("data:") else src[:200] + ("…" if len(src) > 200 else ""))
        lines.append("")
        lines.append("HTML:")
        lines.append(tag_text if len(tag_text) < 600 else tag_text[:600] + "…")

        win = tk.Toplevel(self.root)
        win.title(self.tr("menu_image_source"))
        win.geometry("640x320")
        win.transient(self.root)
        text = tk.Text(win, wrap=tk.WORD, padx=8, pady=8)
        text.insert("1.0", "\n".join(lines))
        text.config(state=tk.DISABLED)
        text.pack(fill=tk.BOTH, expand=True)

        def copy():
            self.root.clipboard_clear()
            self.root.clipboard_append(full_source)

        buttons = ttk.Frame(win)
        buttons.pack(fill=tk.X, padx=8, pady=6)
        ttk.Button(buttons, text=self.tr("btn_copy_source"), command=copy).pack(side=tk.LEFT)
        ttk.Button(buttons, text=self.tr("btn_close"), command=win.destroy).pack(side=tk.RIGHT)

    def _add_folder_images(self, link=False):
        """Adds all images of a folder to the message: into the HTML body, or as attachments.
        With link=True the images are only linked (file: URIs) into the HTML body."""
        indexes = self._selected_indexes()
        if len(indexes) != 1:
            return
        folder = filedialog.askdirectory(
            title=self.tr("dlg_add_folder_images"),
            initialdir=getattr(self, "last_image_dir", None) or None,
        )
        if not folder:
            return
        self.last_image_dir = folder

        files = []
        for path in sorted(Path(folder).iterdir(), key=lambda p: p.name.casefold()):
            ctype = mimetypes.guess_type(path.name)[0] or ""
            if path.is_file() and ctype.startswith("image/"):
                files.append((path, ctype))
        if not files:
            messagebox.showinfo(
                self.tr("menu_add_folder_images"), self.tr("msg_no_folder_images")
            )
            return

        item = self.messages[indexes[0]]
        updated = deepcopy(item["message"])
        try:
            html_part = next(
                (
                    part
                    for part in updated.walk()
                    if not part.is_multipart()
                    and part.get_content_type() == "text/html"
                    and part.get_content_disposition() != "attachment"
                    and not part.get_filename()
                ),
                None,
            )
            if html_part is None and link:
                updated.add_alternative("<html><body></body></html>", subtype="html")
                html_part = next(
                    part
                    for part in updated.walk()
                    if not part.is_multipart() and part.get_content_type() == "text/html"
                )
            if html_part is not None:
                def image_src(path, ctype):
                    if link:
                        return path.resolve().as_uri()
                    return f"data:{ctype};base64,{base64.b64encode(path.read_bytes()).decode('ascii')}"

                tags = "".join(
                    '<p><img src="{}" alt="{}"></p>'.format(
                        image_src(path, ctype),
                        path.name.replace("&", "&amp;").replace('"', "&quot;"),
                    )
                    for path, ctype in files
                )
                html = html_part.get_content()
                position = html.lower().rfind("</body>")
                html = (
                    html + tags
                    if position < 0
                    else html[:position] + tags + html[position:]
                )
                html_part.set_content(html, subtype="html")
            else:
                for path, ctype in files:
                    maintype, subtype = ctype.split("/", 1)
                    updated.add_attachment(
                        path.read_bytes(),
                        maintype=maintype,
                        subtype=subtype,
                        filename=path.name,
                    )
        except (OSError, TypeError, ValueError) as err:
            messagebox.showerror(
                self.tr("msg_err_title"), self.tr("msg_att_add_err", err=err)
            )
            return

        item["message"] = updated
        item["edited"] = True
        self._refresh_list_labels()
        self._update_edited_counter()
        self._on_message_selected()
        self.edit_body_var.set(False)
        self._toggle_body_edit_mode()

    def _save_images_to_folder(self):
        """Saves every image shown in the body (embedded, remote and attached) to a folder."""
        folder = filedialog.askdirectory(title=self.tr("dlg_save_images"))
        if not folder:
            return
        folder = Path(folder)
        found = []  # (suggested name, content type, data)
        failed = 0

        for number, tag in enumerate(
            re.finditer(r"<img\b[^>]*>", self.current_html or "", re.I), 1
        ):
            src_match = re.search(
                r"""\bsrc\s*=\s*(["'])(.*?)\1""", tag.group(0), re.I | re.DOTALL
            )
            src = src_match.group(2).strip().replace("&amp;", "&") if src_match else ""
            try:
                if src.startswith("data:image/") and "," in src:
                    header, payload = src.split(",", 1)
                    ctype = header[5:].split(";")[0]
                    data = (
                        base64.b64decode(unquote(payload))
                        if ";base64" in header
                        else unquote_to_bytes(payload)
                    )
                    found.append((f"image_{number}", ctype, data))
                elif src.lower().startswith(("http://", "https://")):
                    ctype, data = self._download_image(src)
                    if not ctype.startswith("image/"):
                        raise ValueError("not an image")
                    name = unquote(Path(src.split("?", 1)[0]).name)
                    found.append((name or f"image_{number}", ctype, data))
            except (OSError, ValueError):
                failed += 1

        for name, data in self.current_extra_images:
            ctype = mimetypes.guess_type(name)[0] or "image/png"
            found.append((name or f"image_{len(found) + 1}", ctype, data))

        saved = 0
        try:
            for name, ctype, data in found:
                name = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", name).strip() or "image"
                if not Path(name).suffix:
                    name += mimetypes.guess_extension(ctype) or ".img"
                target = folder / name
                counter = 1
                while target.exists():
                    target = folder / f"{Path(name).stem}_{counter}{Path(name).suffix}"
                    counter += 1
                target.write_bytes(data)
                saved += 1
        except OSError as err:
            messagebox.showerror(self.tr("msg_err_title"), str(err))
            return
        messagebox.showinfo(
            self.tr("menu_save_images"),
            self.tr("msg_images_saved", ok=saved, fail=failed),
        )

    def _download_remote_images(self, to_folder=False):
        """Downloads every http(s) <img> of the message and embeds it as a data: URI,
        or with to_folder saves it into a folder and links the img to that file."""
        indexes = self._selected_indexes()
        if len(indexes) != 1:
            return
        folder = None
        if to_folder:
            chosen = filedialog.askdirectory(
                title=self.tr("dlg_save_images"),
                initialdir=getattr(self, "last_image_dir", None) or None,
            )
            if not chosen:
                return
            folder = Path(chosen)
            self.last_image_dir = chosen
        item = self.messages[indexes[0]]
        updated = deepcopy(item["message"])
        img_re = re.compile(r"<img\b[^>]*>", re.IGNORECASE)
        src_re = re.compile(r"""(src\s*=\s*)(["'])(https?://.*?)\2""", re.IGNORECASE | re.DOTALL)
        cache = {}
        done = failed = 0

        self.root.config(cursor="watch")
        self.root.update_idletasks()
        try:
            for part in updated.walk():
                if (
                    part.is_multipart()
                    or part.get_content_type() != "text/html"
                    or part.get_content_disposition() == "attachment"
                    or part.get_filename()
                ):
                    continue
                html = part.get_content()

                def embed(tag_match):
                    nonlocal done, failed
                    tag = tag_match.group(0)
                    src_match = src_re.search(tag)
                    if not src_match:
                        return tag
                    url = src_match.group(3).strip().replace("&amp;", "&")
                    if url not in cache:
                        try:
                            ctype, data = self._download_image(url)
                            if not ctype.startswith("image/"):
                                raise ValueError("not an image")
                            if folder is None:
                                cache[url] = f"data:{ctype};base64,{base64.b64encode(data).decode('ascii')}"
                            else:
                                cache[url] = self._save_to_folder(folder, url, ctype, data)
                        except (OSError, ValueError):
                            cache[url] = None
                    if cache[url] is None:
                        failed += 1
                        return tag
                    done += 1
                    return (
                        tag[: src_match.start()]
                        + f'{src_match.group(1)}"{cache[url]}"'
                        + tag[src_match.end():]
                    )

                new_html = img_re.sub(embed, html)
                if new_html != html:
                    part.set_content(new_html, subtype="html")
        finally:
            self.root.config(cursor="")

        if done:
            item["message"] = updated
            item["edited"] = True
            self._refresh_list_labels()
            self._update_edited_counter()
            self._on_message_selected()
            self.edit_body_var.set(False)
            self._toggle_body_edit_mode()
        messagebox.showinfo(
            self.tr("msg_err_title") if not done else self.tr("menu_download_images"),
            self.tr("msg_images_downloaded", ok=done, fail=failed),
        )

    @staticmethod
    def _save_to_folder(folder, url, ctype, data):
        """Writes an image into folder (name from the URL, never overwriting) and returns its file URI."""
        name = re.sub(
            r'[<>:"/\\|?*\x00-\x1f]',
            "_",
            unquote(Path(url.split("?", 1)[0].split("#", 1)[0]).name),
        ).strip(" .")
        stem = Path(name).stem or "image"
        suffix = (
            Path(name).suffix
            if (mimetypes.guess_type(name)[0] or "").startswith("image/")
            else mimetypes.guess_extension(ctype) or ".img"
        )
        target = folder / f"{stem}{suffix}"
        counter = 1
        while target.exists():
            target = folder / f"{stem}_{counter}{suffix}"
            counter += 1
        target.write_bytes(data)
        return target.resolve().as_uri()

    @staticmethod
    def _download_image(url):
        request = Request(url, headers={"User-Agent": "Mozilla/5.0"})
        with urlopen(request, timeout=15) as response:
            content_type = response.headers.get_content_type()
            data = response.read(TkHTMLRenderer.MAX_REMOTE_IMAGE_BYTES + 1)
        if len(data) > TkHTMLRenderer.MAX_REMOTE_IMAGE_BYTES:
            raise ValueError("image too large")
        return content_type, data

    def _replace_inline_image(self, ordinal, from_folder=False, link=False):
        indexes = self._selected_indexes()
        if len(indexes) != 1:
            return
        path = None
        if from_folder or link:
            path = filedialog.askopenfilename(
                title=self.tr("dlg_replace_image"),
                initialdir=getattr(self, "last_image_dir", None) or None,
                filetypes=[
                    (self.tr("ft_images"), "*.png *.jpg *.jpeg *.gif *.bmp *.webp"),
                    (self.tr("ft_all"), "*.*"),
                ],
            )
            if not path:
                return
            self.last_image_dir = str(Path(path).parent)
        else:
            url = simpledialog.askstring(
                self.tr("dlg_replace_image"), self.tr("lbl_image_url"), parent=self.root
            )
            if not url or not url.strip():
                return
            url = url.strip()
            if not re.match(r"https?://", url, re.I):
                url = "https://" + url

        item = self.messages[indexes[0]]
        try:
            if path:
                data = Path(path).read_bytes()
                content_type = mimetypes.guess_type(path)[0] or ""
            else:
                content_type, data = self._download_image(url)
            if not content_type.startswith("image/"):
                raise ValueError("not an image")
            updated = deepcopy(item["message"])
            self._replace_html_image(
                updated, ordinal, content_type, data, link_uri=Path(path).resolve().as_uri() if link else None
            )
        except (OSError, ValueError, TypeError, LookupError) as err:
            messagebox.showerror(
                self.tr("msg_err_title"), self.tr("msg_img_replace_err", err=err)
            )
            return

        item["message"] = updated
        item["edited"] = True
        self._refresh_list_labels()
        self._update_edited_counter()
        self._on_message_selected()
        self.edit_body_var.set(False)
        self._toggle_body_edit_mode()

    @staticmethod
    def _replace_html_image(message, ordinal, content_type, data, link_uri=None):
        """Replaces the ordinal-th <img> of the HTML parts, mirroring _on_message_selected.
        With link_uri the img src is only pointed at that URI instead of embedding data."""
        img_re = re.compile(r"<img\b[^>]*>", re.IGNORECASE)
        src_re = re.compile(r"""(src\s*=\s*)(["'])(.*?)\2""", re.IGNORECASE | re.DOTALL)
        parts = list(message.walk())
        remaining = ordinal
        for part in parts:
            if (
                part.is_multipart()
                or part.get_content_type() != "text/html"
                or part.get_content_disposition() == "attachment"
                or part.get_filename()
            ):
                continue
            html = part.get_content()
            tags = list(img_re.finditer(html))
            if remaining >= len(tags):
                remaining -= len(tags)
                continue

            tag = tags[remaining]
            src_match = src_re.search(tag.group(0))
            src = unquote(src_match.group(3)).strip() if src_match else ""
            if src.lower().startswith("cid:") and not link_uri:
                cid = src[4:].strip().casefold()
                for image_part in parts:
                    image_cid = str(image_part.get("Content-ID") or "").strip("<> ").casefold()
                    if image_cid == cid and image_part.get_content_maintype() == "image":
                        del image_part["Content-Type"]
                        image_part["Content-Type"] = content_type
                        del image_part["Content-Transfer-Encoding"]
                        image_part["Content-Transfer-Encoding"] = "base64"
                        image_part.set_payload(
                            base64.encodebytes(data).decode("ascii")
                        )
                        return
            data_uri = link_uri or f"data:{content_type};base64,{base64.b64encode(data).decode('ascii')}"
            if src_match:
                new_tag = (
                    tag.group(0)[: src_match.start()]
                    + f'{src_match.group(1)}"{data_uri}"'
                    + tag.group(0)[src_match.end():]
                )
            else:
                new_tag = tag.group(0).replace("<img", f'<img src="{data_uri}"', 1)
            new_html = html[: tag.start()] + new_tag + html[tag.end():]
            part.set_content(new_html, subtype="html")
            return
        raise ValueError("image not found")

    def _toggle_body_edit_mode(self):
        if len(self._selected_indexes()) != 1:
            self._set_body_readonly_mode()
            return

        if self.edit_body_var.get():
            editable_text = self.current_text
            if not editable_text and self.current_html:
                stripper = HTMLStripper()
                stripper.feed(self.current_html)
                editable_text = stripper.get_text().strip()

            self.body_text.config(state=tk.NORMAL, background="#fffef0")
            self.body_text.delete("1.0", tk.END)
            self.body_text.insert("1.0", editable_text or "")
            self.apply_body_btn.config(state=tk.NORMAL)
            self.cancel_body_btn.config(state=tk.NORMAL)
        else:
            self._set_body_readonly_mode()
            self._refresh_body_view()

    def _cancel_body_changes(self):
        self._on_message_selected()

    def _apply_body_changes(self):
        indexes = self._selected_indexes()
        if len(indexes) != 1:
            return
        new_text = self.body_text.get("1.0", "end-1c")
        item = self.messages[indexes[0]]
        updated = deepcopy(item["message"])

        self._replace_message_body(updated, new_text)
        item["message"] = updated
        item["edited"] = True

        self._set_body_readonly_mode()
        self._refresh_list_labels()
        self._update_edited_counter()
        self._on_message_selected()
        messagebox.showinfo(
            self.tr("msg_body_applied_title"), self.tr("msg_body_applied")
        )

    def _add_attachments(self, parent_win=None):
        indexes = self._selected_indexes()
        if len(indexes) != 1:
            return
        paths = filedialog.askopenfilenames(
            title=self.tr("dlg_add_att"),
            filetypes=[(self.tr("ft_all"), "*.*")],
            parent=parent_win or self.root,
        )
        if not paths:
            return

        item = self.messages[indexes[0]]
        pending_text = (
            self.body_text.get("1.0", "end-1c") if self.edit_body_var.get() else None
        )
        updated = deepcopy(item["message"])
        try:
            for name in paths:
                path = Path(name)
                data = path.read_bytes()
                content_type, encoding = mimetypes.guess_type(path.name)
                if content_type is None or encoding is not None:
                    content_type = "application/octet-stream"
                maintype, subtype = content_type.split("/", 1)
                updated.add_attachment(
                    data, maintype=maintype, subtype=subtype, filename=path.name
                )
        except (OSError, TypeError, ValueError) as err:
            messagebox.showerror(
                self.tr("msg_err_title"), self.tr("msg_att_add_err", err=err)
            )
            return

        item["message"] = updated
        item["edited"] = True
        self._refresh_list_labels()
        self._update_edited_counter()
        self._on_message_selected()
        if pending_text is not None and self.edit_body_var.get():
            self.body_text.delete("1.0", tk.END)
            self.body_text.insert("1.0", pending_text)

    @staticmethod
    def _remove_part_from_message(message, target):
        def remove_from_payload(parent):
            payload = parent.get_payload()
            if not isinstance(payload, list):
                return False
            for part in list(payload):
                if part is target:
                    payload.remove(part)
                    return True
                if remove_from_payload(part):
                    return True
            return False

        remove_from_payload(message)

    @staticmethod
    def _remove_uuencode_block(text, block_index):
        if block_index < 0:
            return text

        current = 0
        pos = 0
        while True:
            match = UU_BEGIN_RE.search(text, pos)
            if not match:
                break

            end_match = re.search(r"(?m)^end\s*$", text[match.end():])
            if not end_match:
                pos = match.end()
                continue

            end_pos = match.end() + end_match.end()
            while end_pos < len(text) and text[end_pos] in "\r\n":
                end_pos += 1

            if current == block_index:
                return text[:match.start()] + text[end_pos:]

            current += 1
            pos = end_pos
        return text

    def _remove_attachments(self, items, parent_win=None):
        if not items:
            return

        grouped = {}
        for att in items:
            message_index = att.get("message_index")
            if message_index is None:
                indexes = self._selected_indexes()
                message_index = indexes[0] if len(indexes) == 1 else None
            if message_index is None:
                continue
            grouped.setdefault(message_index, []).append(att)

        for message_index, attachments in grouped.items():
            item = self.messages[message_index]
            updated = deepcopy(item["message"])
            walk_parts = list(updated.walk())

            for att in sorted(
                attachments,
                key=lambda value: value.get("part_index", -1),
                reverse=True,
            ):
                part_index = att.get("part_index")
                if part_index is None or not 0 <= part_index < len(walk_parts):
                    continue

                target = walk_parts[part_index]
                if att["source"] == "UUencode":
                    if target.get_content_type() in (
                        "application/x-uuencode",
                        "text/x-uuencode",
                    ):
                        self._remove_part_from_message(updated, target)
                        continue
                    content = target.get_content()
                    if isinstance(content, str):
                        clean_text = self._remove_uuencode_block(
                            content, att.get("block_index", 0)
                        )
                        target.set_content(clean_text)
                    continue

                self._remove_part_from_message(updated, target)

            item["message"] = updated
            item["edited"] = True

        self._refresh_list_labels()
        self._update_edited_counter()
        self._on_message_selected()

    @staticmethod
    def _replace_message_body(message, text):
        if not message.is_multipart():
            message.set_content(text)
            return

        body_parts = []

        def find_body_parts(parent):
            payload = parent.get_payload()
            if not isinstance(payload, list):
                return
            for part in list(payload):
                if part.is_multipart():
                    find_body_parts(part)
                elif (
                    part.get_content_disposition() != "attachment"
                    and not part.get_filename()
                    and part.get_content_type() in ("text/plain", "text/html")
                ):
                    body_parts.append((parent, part))

        find_body_parts(message)
        if not body_parts:
            new_part = EmailMessage(policy=policy.default)
            new_part.set_content(text)
            message.get_payload().insert(0, new_part)
            return

        first_parent, first_part = body_parts[0]
        first_part.set_content(text)
        for parent, part in body_parts[1:]:
            parent.get_payload().remove(part)

    def _refresh_body_view(self):
        if self.edit_body_var.get():
            return

        self.body_text.config(state=tk.NORMAL)
        self.body_text.delete("1.0", tk.END)

        if self.show_html_var.get() and self.current_html:
            renderer = TkHTMLRenderer(self.body_text)
            renderer.feed(self.current_html)
        elif self.current_text:
            self.body_text.insert("1.0", self.current_text.strip())
        elif self.current_html:
            stripper = HTMLStripper()
            stripper.feed(self.current_html)
            self.body_text.insert("1.0", stripper.get_text().strip())
        else:
            self.body_text.insert("1.0", self.tr("msg_no_text"))

        self._append_extra_images()
        self.body_text.config(state=tk.DISABLED)

    def _append_extra_images(self):
        extras = getattr(self, "current_extra_images", None) or []
        if not extras:
            return
        if not hasattr(self.body_text, "inline_images") or not (
            self.show_html_var.get() and self.current_html
        ):
            self.body_text.inline_images = []
        for name, data in extras:
            photo = make_photo_image(
                data,
                self.body_text.winfo_width() - 40
                if self.body_text.winfo_width() > 140
                else MAX_INLINE_IMAGE_WIDTH,
            )
            self.body_text.insert(tk.END, "\n\n" + (f"{name}\n" if name else ""))
            if photo is None:
                continue
            self.body_text.inline_images.append(photo)
            self.body_text.image_create(tk.END, image=photo)

    def _update_message_status(self, indexes):
        edited_count = sum(1 for idx in indexes if self.messages[idx]["edited"])
        saved_count = len(indexes) - edited_count
        if len(indexes) > 1:
            text = self.tr(
                "message_status_multi", edited=edited_count, saved=saved_count
            )
        elif edited_count:
            text = self.tr("message_status_edited")
        elif indexes:
            text = self.tr("message_status_saved")
        else:
            text = ""
        self.message_status_label.config(text=text)

    def _open_in_browser(self):
        if not self.current_html:
            return
        try:
            with tempfile.NamedTemporaryFile(
                mode="w", encoding="utf-8", suffix=".html", delete=False
            ) as tmp:
                tmp.write(self.current_html)
                tmp_path = tmp.name
            webbrowser.open(Path(tmp_path).as_uri())
        except Exception as e:
            messagebox.showerror(
                self.tr("msg_err_title"), self.tr("msg_browser_err", err=e)
            )

    def _save_html(self):
        if not self.current_html:
            return

        indexes = self._selected_indexes()
        if len(indexes) == 1:
            src = self.messages[indexes[0]]["path"]
            initialdir = str(src.parent)
            initialfile = f"{src.stem}.html"
        else:
            initialdir = None
            initialfile = "message.html"

        save_path = filedialog.asksaveasfilename(
            title=self.tr("dlg_save_html"),
            initialdir=initialdir,
            initialfile=initialfile,
            defaultextension=".html",
            filetypes=[(self.tr("ft_html"), "*.html"), (self.tr("ft_all"), "*.*")],
        )
        if not save_path:
            return

        try:
            with open(save_path, "w", encoding="utf-8", newline="") as f:
                f.write(self.current_html)
            messagebox.showinfo(
                self.tr("msg_saved_title"),
                self.tr("msg_saved_file", path=save_path),
            )
        except Exception as e:
            messagebox.showerror(
                self.tr("msg_err_title"), self.tr("msg_save_err", err=e)
            )

    def save_selected_eml(self):
        indexes = self._selected_indexes()
        if not indexes:
            return

        if len(indexes) == 1:
            item = self.messages[indexes[0]]
            src = item["path"]
            default_name = f"{src.stem}_edited.eml" if item["edited"] else src.name

            save_path = filedialog.asksaveasfilename(
                title=self.tr("dlg_save_eml"),
                initialdir=str(src.parent),
                initialfile=default_name,
                defaultextension=".eml",
                filetypes=[(self.tr("ft_eml"), "*.eml"), (self.tr("ft_all"), "*.*")],
            )
            if not save_path:
                return

            try:
                with open(save_path, "wb") as f:
                    f.write(item["message"].as_bytes(policy=policy.default))
                item["path"] = Path(save_path)
                item["edited"] = False
                self._refresh_list_labels()
                self._update_edited_counter()
                self._on_message_selected()
                messagebox.showinfo(
                    self.tr("msg_saved_title"),
                    self.tr("msg_saved_file", path=save_path),
                )
            except Exception as e:
                messagebox.showerror(
                    self.tr("msg_err_title"), self.tr("msg_save_err", err=e)
                )
            return

        out_dir = filedialog.askdirectory(
            title=self.tr("dlg_save_multi_eml", n=len(indexes))
        )
        if not out_dir:
            return

        out_path = Path(out_dir)
        saved_count = 0
        try:
            for idx in indexes:
                item = self.messages[idx]
                src = item["path"]
                base_name = f"{src.stem}_edited.eml" if item["edited"] else src.name
                dest = self._unique_dest_path(out_path, base_name)
                with open(dest, "wb") as f:
                    f.write(item["message"].as_bytes(policy=policy.default))
                item["path"] = dest
                item["edited"] = False
                saved_count += 1

            self._refresh_list_labels()
            self._update_edited_counter()
            self._on_message_selected()
            messagebox.showinfo(
                self.tr("msg_saved_title"),
                self.tr("msg_saved_multi", n=saved_count, folder=out_dir),
            )
        except Exception as e:
            messagebox.showerror(
                self.tr("msg_err_title"), self.tr("msg_save_err", err=e)
            )

    def save_all_edited(self):
        edited_items = [item for item in self.messages if item["edited"]]
        if not edited_items:
            return

        out_dir = filedialog.askdirectory(
            title=self.tr("dlg_save_edited", n=len(edited_items))
        )
        if not out_dir:
            return

        out_path = Path(out_dir)
        saved_count = 0
        try:
            for item in edited_items:
                src = item["path"]
                dest = self._unique_dest_path(out_path, f"{src.stem}_edited.eml")
                with open(dest, "wb") as f:
                    f.write(item["message"].as_bytes(policy=policy.default))
                item["path"] = dest
                item["edited"] = False
                saved_count += 1

            self._refresh_list_labels()
            self._update_edited_counter()
            self._on_message_selected()
            messagebox.showinfo(
                self.tr("msg_saved_title"),
                self.tr("msg_saved_multi", n=saved_count, folder=out_dir),
            )
        except Exception as e:
            messagebox.showerror(
                self.tr("msg_err_title"), self.tr("msg_save_err", err=e)
            )

    @staticmethod
    def _unique_dest_path(folder, filename):
        dest = Path(folder) / filename
        counter = 1
        while dest.exists():
            dest = Path(folder) / f"{Path(filename).stem}_{counter}{Path(filename).suffix}"
            counter += 1
        return dest

    @staticmethod
    def _format_size(size_bytes):
        for unit in ("B", "KB", "MB", "GB"):
            if size_bytes < 1024:
                return f"{size_bytes:.1f} {unit}"
            size_bytes /= 1024
        return f"{size_bytes:.1f} TB"

    def _open_attachments_dialog(self):
        indexes = self._selected_indexes()
        if not self.current_attachments and len(indexes) != 1:
            return

        dialog = tk.Toplevel(self.root)
        dialog.title(self.tr("dlg_att_title", n=len(self.current_attachments)))
        dialog.geometry("540x360")
        dialog.transient(self.root)
        dialog.grab_set()

        frame = ttk.Frame(dialog, padding=10)
        frame.pack(fill=tk.BOTH, expand=True)

        ttk.Label(
            frame,
            text=self.tr("lbl_att_hint"),
            font=("TkDefaultFont", 10, "bold"),
        ).pack(anchor=tk.W, pady=(0, 6))

        list_frame = ttk.Frame(frame)
        list_frame.pack(fill=tk.BOTH, expand=True, pady=(0, 10))

        att_listbox = tk.Listbox(list_frame, selectmode=tk.EXTENDED)
        scrollbar = ttk.Scrollbar(
            list_frame, orient=tk.VERTICAL, command=att_listbox.yview
        )
        att_listbox.configure(yscrollcommand=scrollbar.set)

        for att in self.current_attachments:
            size_str = self._format_size(len(att["data"]))
            tag = " [UUencode]" if att["source"] == "UUencode" else ""
            att_listbox.insert(tk.END, f"{att['filename']}  ({size_str}){tag}")

        att_listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        att_listbox.selection_set(0)

        def refresh_list():
            att_listbox.delete(0, tk.END)
            for att in self.current_attachments:
                size_str = self._format_size(len(att["data"]))
                tag = " [UUencode]" if att["source"] == "UUencode" else ""
                att_listbox.insert(tk.END, f"{att['filename']}  ({size_str}){tag}")
            dialog.title(self.tr("dlg_att_title", n=len(self.current_attachments)))

        def add_selected():
            if len(self._selected_indexes()) != 1:
                return
            self._add_attachments(parent_win=dialog)
            refresh_list()

        def open_selected():
            sel = att_listbox.curselection()
            if not sel:
                return
            att = self.current_attachments[sel[0]]
            try:
                with tempfile.NamedTemporaryFile(
                    suffix=Path(att["filename"]).suffix, delete=False
                ) as tmp:
                    tmp.write(att["data"])
                    tmp_path = tmp.name
                if os.name == "nt":
                    os.startfile(tmp_path)
                else:
                    subprocess.Popen(["xdg-open", tmp_path])
            except Exception as e:
                messagebox.showerror(
                    self.tr("msg_err_title"),
                    self.tr("msg_att_open_err", err=e),
                    parent=dialog,
                )

        def remove_selected():
            sel = att_listbox.curselection()
            if not sel:
                return
            chosen = [self.current_attachments[i] for i in sel]
            self._remove_attachments(chosen, parent_win=dialog)
            refresh_list()

        att_listbox.bind("<Double-1>", lambda _e: open_selected())

        buttons = ttk.Frame(frame)
        buttons.pack(fill=tk.X)
        icons = self._icons

        def icon_button(text, icon, command):
            return ttk.Button(
                buttons, text=text, command=command,
                image=icons[icon], compound=tk.LEFT,
            )

        add_btn = icon_button(self.tr("btn_add_att"), "plus", add_selected)
        add_btn.pack(side=tk.LEFT, padx=(0, 6))
        if len(self._selected_indexes()) != 1:
            add_btn.config(state=tk.DISABLED)
        icon_button(self.tr("btn_att_open"), "folder", open_selected).pack(
            side=tk.LEFT, padx=(0, 6)
        )
        icon_button(self.tr("btn_att_remove"), "trash", remove_selected).pack(
            side=tk.LEFT
        )
        icon_button(self.tr("btn_close"), "cross_gray", dialog.destroy).pack(
            side=tk.RIGHT
        )


if __name__ == "__main__":
    root = tk.Tk()
    EmlEditorApp(root)
    root.mainloop()
