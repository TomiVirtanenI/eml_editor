import base64
import binascii
import ctypes
import io
import json
import math
import mimetypes
import os
import platform
import re
import shutil
import subprocess
import tempfile
import threading
import tkinter as tk
import uuid
import webbrowser
from copy import deepcopy
from email import policy
from email.message import EmailMessage
from email.parser import BytesParser
from html import escape, unescape
from html.parser import HTMLParser
from pathlib import Path
from queue import Empty, Queue
from tkinter import filedialog, font, messagebox, simpledialog, ttk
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

    def __init__(self, text_widget, hidden_image_data=()):
        super().__init__(convert_charrefs=True)
        self.tw = text_widget
        self.hidden_image_data = hidden_image_data
        self.root_text = text_widget
        self.render_token = getattr(text_widget, "_body_render_token", 0)
        self._last_was_image = False
        self._join_quantity_on_next_text = False
        self._style_tag_counter = 0
        self._style_owner_tags = {}
        self.tag_stack = []
        self.hidden_depth = 0
        self.link_counter = 0
        self.list_depth = 0
        self.image_counter = 0  # Ordinal of each <img> tag, used to find it again when editing
        self.images = []  # Keeps references so Tk doesn't garbage-collect images
        text_widget.inline_images = self.images
        self.table_stack = []
        self.floating_image = None

    @staticmethod
    def _style(attrs):
        return {
            key.strip().lower(): value.strip()
            for entry in (attrs.get("style") or "").split(";")
            if ":" in entry
            for key, value in [entry.split(":", 1)]
        }

    def _embedded_text(self, parent, frame, background, foreground):
        cell = tk.Text(
            frame, wrap=tk.WORD, width=1, height=1, borderwidth=0,
            highlightthickness=0, background=background,
            foreground=foreground, font=("TkDefaultFont", 10),
        )

        def scroll_body(event):
            if event.num in (4, 5):
                self.root_text.event_generate(f"<Button-{event.num}>")
            else:
                self.root_text.event_generate("<MouseWheel>", delta=event.delta)
            return "break"

        cell.bind("<MouseWheel>", scroll_body)
        for button in (4, 5):
            cell.bind(f"<Button-{button}>", scroll_body)
        for tag in ("bold", "italic", "underline", "h1", "h2", "quote", "code", "hr"):
            if tag not in parent.tag_names():
                continue
            for option in ("font", "foreground", "background", "underline", "lmargin1", "lmargin2", "spacing3"):
                value = parent.tag_cget(tag, option)
                if value:
                    cell.tag_configure(tag, **{option: value})
        callback = getattr(parent, "_body_right_click", None)
        if callback:
            cell._body_right_click = callback
            cell.bind("<Button-3>", callback)
        return cell

    def _start_floating_image(self, attrs, width, height):
        parent = self.tw
        background = parent.cget("background")
        foreground = parent.cget("foreground")
        frame = tk.Frame(parent, background=background)
        parent.window_create(tk.END, window=frame, align=tk.TOP)
        image_text = self._embedded_text(parent, frame, background, foreground)
        metrics = font.Font(font=image_text.cget("font"))
        image_text.configure(
            width=max(1, math.ceil(width / max(1, metrics.measure("0")))),
            height=max(1, math.ceil(height / max(1, metrics.metrics("linespace")))),
        )
        image_text.grid(row=0, column=0, sticky="nw")
        self.tw = image_text
        self._insert_image(attrs)
        image_text.configure(state=tk.DISABLED)
        self.tw = parent
        self.floating_image = {"parent": parent, "frame": frame, "width": width}

    def _start_floating_text(self):
        floating = self.floating_image
        parent, frame = floating["parent"], floating["frame"]
        cell = self._embedded_text(parent, frame, parent.cget("background"), parent.cget("foreground"))
        available = parent.winfo_width()
        if available <= 140:
            available = MAX_INLINE_IMAGE_WIDTH
        char_width = max(1, font.Font(font=cell.cget("font")).measure("0"))
        cell.configure(width=max(1, (available - floating["width"] - 40) // char_width))
        cell.grid(row=0, column=1, sticky="nw", padx=(14, 0))
        floating["text"] = cell
        self.tw = cell

    def _finish_floating_text(self):
        floating = self.floating_image
        cell = floating.get("text")
        if cell:
            cell.update_idletasks()
            lines = cell.count("1.0", "end-1c", "displaylines")
            cell.configure(height=max(1, (lines[0] if lines else 0) + 1), state=tk.DISABLED)
        self.tw = floating["parent"]
        self.floating_image = None

    def _start_colored_table(self, attrs):
        style = self._style(attrs)
        background = style.get("background-color") or style.get("background") or attrs.get("bgcolor")
        if not background or not re.fullmatch(r"#[0-9a-fA-F]{3}(?:[0-9a-fA-F]{3})?|[a-zA-Z]+", background):
            return False
        try:
            self.tw.winfo_rgb(background)
            foreground = style.get("color", self.tw.cget("foreground"))
            self.tw.winfo_rgb(foreground)
        except tk.TclError:
            return False
        self._newline(1)
        frame = tk.Frame(self.tw, background=background, padx=16, pady=16)
        self.tw.window_create(tk.END, window=frame, align=tk.TOP)
        self.table_stack.append({
            "frame": frame, "parent": self.tw, "background": background,
            "foreground": foreground, "row": -1, "column": 0, "cells": [], "nested": 0,
        })
        return True

    def _start_table_cell(self, attrs):
        table = self.table_stack[-1]
        style = self._style(attrs)
        padding = style.get("padding", "0").split()[0]
        padding = int(padding[:-2]) if re.fullmatch(r"\d+px", padding) else 0
        cell = self._embedded_text(
            table["parent"], table["frame"], table["background"], table["foreground"]
        )
        cell.grid(row=table["row"], column=table["column"], sticky="nsew", padx=padding, pady=padding)
        table["cells"].append(cell)
        table["column"] += 1
        self.tw = cell

    def _finish_colored_table(self):
        table = self.table_stack.pop()
        self.tw = table["parent"]
        frame = table["frame"]
        columns = max((int(cell.grid_info()["column"]) for cell in table["cells"]), default=-1) + 1
        if columns:
            available = self.tw.winfo_width()
            if available <= 140:
                available = MAX_INLINE_IMAGE_WIDTH
            for column in range(columns):
                frame.grid_columnconfigure(column, weight=1, uniform="html_columns")
            for cell in table["cells"]:
                char_width = max(1, font.Font(font=cell.cget("font")).measure("0"))
                padding = int(cell.grid_info()["padx"])
                cell.configure(width=max(1, (available // columns - 32 - 2 * padding) // char_width))
                cell.update_idletasks()
                lines = cell.count("1.0", "end-1c", "displaylines")
                cell.configure(height=max(1, (lines[0] if lines else 0) + 1), state=tk.DISABLED)
        self.tw.insert(tk.END, "\n")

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
            elif t.startswith("style_"):
                tags.append(t)
            elif t.startswith("link_"):
                tags.append(t)
        return tuple(tags)

    def _push_inline_style(self, attrs, owner_tag):
        style = self._style(attrs)
        if not style:
            return
        options = {}
        weight = style.get("font-weight", "").lower()
        font_style = "italic" if style.get("font-style", "").lower() == "italic" else "normal"
        font_weight = "normal"
        if weight in ("bold", "bolder") or weight.isdigit() and int(weight) >= 600:
            font_weight = "bold"
        if font_style == "italic" or font_weight == "bold":
            options["font"] = ("TkDefaultFont", 10, font_weight, font_style)
        if "underline" in style.get("text-decoration", "").lower():
            options["underline"] = True
        color = style.get("color")
        if color:
            try:
                self.tw.winfo_rgb(color)
                options["foreground"] = color
            except tk.TclError:
                pass
        if not options:
            return
        self._style_tag_counter += 1
        tag = f"style_{self._style_tag_counter}"
        self.tw.tag_configure(tag, **options)
        self.tag_stack.append(tag)
        self._style_owner_tags.setdefault(owner_tag, []).append(tag)

    def _newline(self, count=1):
        if self._last_was_image:
            self._last_was_image = False
            return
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

        attrs_dict = dict(attrs)
        self._push_inline_style(attrs_dict, tag)
        if tag == "p" and self.floating_image and "text" not in self.floating_image:
            self._start_floating_text()
        if tag == "table":
            if self.table_stack:
                self.table_stack[-1]["nested"] += 1
            elif self._start_colored_table(attrs_dict):
                return
        if self.table_stack and self.table_stack[-1]["nested"] == 0:
            table = self.table_stack[-1]
            if tag == "tr":
                table["row"] += 1
                table["column"] = 0
                return
            if tag in ("td", "th"):
                self._start_table_cell(attrs_dict)
                return
        if tag in ("video",) and attrs_dict.get("poster"):
            self._insert_image({"src": attrs_dict["poster"]})
        elif tag == "image":
            svg_src = attrs_dict.get("href") or attrs_dict.get("xlink:href")
            if svg_src:
                self._insert_image({"src": svg_src})
        elif tag not in ("img", "a"):
            style = attrs_dict.get("style") or ""
            for url_match in re.finditer(
                r"url\(\s*[\"']?([^\"')]+)[\"']?\s*\)",
                style,
                re.I,
            ):
                self._insert_image({"src": url_match.group(1).strip()})
        if tag in ("meta", "link", "input", "col", "wbr", "area", "base"):
            if tag in ("input",) and dict(attrs).get("type", "").lower() == "image":
                self._insert_image(dict(attrs))
            return
        if tag == "br":
            if self._last_was_image:
                return
            current_line = self.tw.get("end-1l linestart", "end-1c")
            if re.search(r"\d{4,}\s*$", current_line):
                self._join_quantity_on_next_text = True
                return
            self.tw.insert(tk.END, "\n")
            return
        if tag == "img":
            if "link_image" in self.tag_stack:
                return
            width = self._css_size(attrs_dict, "width")
            height = self._css_size(attrs_dict, "height")
            if (
                not self.floating_image
                and self._style(attrs_dict).get("float", "").lower() == "left"
                and width and height
            ):
                self._start_floating_image(attrs_dict, width, height)
                return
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
                link_style = self._style(attrs_dict)
                foreground = self.tw.cget("foreground") if link_style.get("color") == "inherit" else "#0066cc"
                underline = link_style.get("text-decoration") != "none"
                self.tw.tag_configure(link_tag, foreground=foreground, underline=underline)
                self.tw.tag_bind(
                    link_tag, "<Button-1>", lambda _e, url=href: webbrowser.open(url)
                )
                link_widget = self.tw
                self.tw.tag_bind(
                    link_tag, "<Enter>", lambda _e, widget=link_widget: widget.config(cursor="hand2")
                )
                self.tw.tag_bind(
                    link_tag, "<Leave>", lambda _e, widget=link_widget: widget.config(cursor="")
                )
                self.tag_stack.append(link_tag)
                if self._insert_link_image(href):
                    self.tag_stack.append("link_image")
                return

        self.tag_stack.append(tag)

    _remote_cache = {}
    _remote_pending = {}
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
                data = response.read(cls.MAX_REMOTE_IMAGE_BYTES + 1)
                if len(data) > cls.MAX_REMOTE_IMAGE_BYTES:
                    data = None
        except (OSError, ValueError):
            data = None
        if data:
            cls._remote_cache[url] = data
        return data

    def _start_remote_image_fetch(self, url, text_widget, fit, size, image_tag, alt):
        cls = type(self)
        finished = cls._remote_pending.get(url)
        if finished is not None and finished.is_set() and url not in cls._remote_cache:
            del cls._remote_pending[url]
            finished = None
        if finished is None:
            finished = threading.Event()
            cls._remote_pending[url] = finished

            def worker():
                try:
                    cls._fetch_remote_image(url)
                finally:
                    finished.set()

            threading.Thread(target=worker, daemon=True).start()

        mark = f"remote_{id(self)}_{self.image_counter}"
        text_widget.mark_set(mark, "end-1c")
        text_widget.mark_gravity(mark, tk.LEFT)
        placeholder = f"[{alt}]" if alt else ""
        if placeholder:
            text_widget.insert(tk.END, placeholder, self._active_tags())
            text_widget.tag_add(image_tag, mark, "end-1c")

        def finish():
            if getattr(self.root_text, "_body_render_token", 0) != self.render_token:
                text_widget.mark_unset(mark)
                return
            if not finished.is_set():
                text_widget.after(40, finish)
                return
            if cls._remote_pending.get(url) is finished:
                del cls._remote_pending[url]
            data = cls._remote_cache.get(url)
            if data:
                photo = make_photo_image(data, fit, size)
                if photo is not None:
                    state = text_widget.cget("state")
                    text_widget.config(state=tk.NORMAL)
                    if placeholder:
                        text_widget.delete(mark, f"{mark}+{len(placeholder)}c")
                    text_widget.image_create(mark, image=photo)
                    text_widget.tag_add(image_tag, mark, f"{mark}+1c")
                    text_widget.config(state=state)
                    self.images.append(photo)
            text_widget.mark_unset(mark)

        text_widget.after(40, finish)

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
        src = (
            attrs.get("src")
            or attrs.get("data-src")
            or attrs.get("data-original")
            or ""
        )
        if not src and attrs.get("srcset"):
            candidates = [
                candidate.strip().split()[0]
                for candidate in attrs["srcset"].split(",")
                if candidate.strip()
            ]
            src = candidates[-1] if candidates else ""
        size = (self._css_size(attrs, "width"), self._css_size(attrs, "height"))
        fit = self._fit_width()
        photo = None
        if src.lower().startswith("data:image/") and "," in src:
            header, payload = src.split(",", 1)
            try:
                data = (
                    base64.b64decode(unquote(payload))
                    if ";base64" in header.lower()
                    else unquote_to_bytes(payload)
                )
                if data in self.hidden_image_data:
                    return
                photo = make_photo_image(data, fit, size)
            except (binascii.Error, ValueError):
                photo = None
        elif src.lower().startswith(("http://", "https://")):
            cached = self._remote_cache.get(src)
            if cached:
                photo = make_photo_image(cached, fit, size)
            elif src not in self._remote_cache:
                self._start_remote_image_fetch(
                    src, self.tw, fit, size, image_tag,
                    (attrs.get("alt") or "").strip(),
                )
                return
        start = self.tw.index("end-1c")
        if photo is not None:
            self.images.append(photo)
            self.tw.image_create(tk.END, image=photo)
            self._last_was_image = True
        else:
            alt = (attrs.get("alt") or "").strip()
            if not alt:
                return
            self.tw.insert(tk.END, f"[{alt}]", self._active_tags())
        self.tw.tag_add(image_tag, start, "end-1c")

    def _insert_link_image(self, src):
        """Loads an image URL used as an HTML anchor target; false means keep it as text."""
        src = (src or "").strip()
        photo = None
        if src.lower().startswith("data:image/") and "," in src:
            header, payload = src.split(",", 1)
            try:
                data = (
                    base64.b64decode(unquote(payload), validate=False)
                    if ";base64" in header.lower()
                    else unquote_to_bytes(payload)
                )
                if data in self.hidden_image_data:
                    return False
                photo = make_photo_image(data, self._fit_width())
            except (binascii.Error, ValueError):
                photo = None
        elif src.lower().startswith(("http://", "https://")):
            data = TkHTMLRenderer._remote_cache.get(src)
            if data:
                photo = make_photo_image(data, self._fit_width())
        if photo is None:
            return False

        self.image_counter += 1
        image_tag = f"img_{self.image_counter - 1}"
        start = self.tw.index("end-1c")
        self.images.append(photo)
        self.tw.image_create(tk.END, image=photo)
        self.tw.tag_add(image_tag, start, "end-1c")
        for tag in self.tag_stack:
            if tag.startswith("link_"):
                self.tw.tag_add(tag, start, "end-1c")
        return True

    def handle_endtag(self, tag):
        tag = tag.lower()
        for style_tag in reversed(self._style_owner_tags.pop(tag, [])):
            if style_tag in self.tag_stack:
                self.tag_stack.remove(style_tag)
        if tag in ("script", "style", "head") and self.hidden_depth:
            self.hidden_depth -= 1
            return
        if self.hidden_depth:
            return

        if self.floating_image and tag in ("div", "td", "th", "table") and "text" not in self.floating_image:
            self._finish_floating_text()
        if self.table_stack:
            table = self.table_stack[-1]
            if tag == "table":
                if table["nested"]:
                    table["nested"] -= 1
                else:
                    self._finish_colored_table()
                    return
            elif table["nested"] == 0:
                if tag in ("td", "th"):
                    self.tw = table["parent"]
                    return
                if tag == "tr":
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
            self.tag_stack = [
                item
                for item in self.tag_stack
                if not item.startswith("link_") and item != "link_image"
            ]
        elif tag in self.tag_stack:
            for i in range(len(self.tag_stack) - 1, -1, -1):
                if self.tag_stack[i] == tag:
                    self.tag_stack.pop(i)
                    break
        if tag == "p" and self.floating_image and "text" in self.floating_image:
            self._finish_floating_text()

    def handle_data(self, data):
        if self.hidden_depth:
            return
        if self.floating_image and "text" not in self.floating_image:
            if not data.strip():
                return
            self._finish_floating_text()
        if self.table_stack and self.tw is self.table_stack[-1]["parent"]:
            return
        if "link_image" in self.tag_stack:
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

        if self._join_quantity_on_next_text:
            self._join_quantity_on_next_text = False
            if re.match(r"^\s*\d+(?:[,.]\d+)?\s*(?:kpl|pcs|pc|st)\b", text, re.I):
                text = " " + text.lstrip()
            else:
                self.tw.insert(tk.END, "\n")
        self.tw.insert(tk.END, text, self._active_tags())
        self._last_was_image = False


class WebView2Preview(tk.Frame):
    """Windows WebView2 preview with message HTML served from memory."""

    ORIGIN = "https://eml-preview.invalid/"
    _com_initialized = False

    def __init__(self, parent, on_error, on_context_menu):
        if os.name != "nt":
            raise RuntimeError("WebView2 requires Windows")

        if not type(self)._com_initialized:
            result = ctypes.windll.ole32.CoInitializeEx(None, 2)
            if result not in (0, 1):
                raise OSError(f"COM STA initialization failed: {result:#x}")
            type(self)._com_initialized = True

        import clr
        from webview.util import interop_dll_path

        clr.AddReference("System.Windows.Forms")
        clr.AddReference(interop_dll_path("Microsoft.Web.WebView2.Core.dll"))
        clr.AddReference(interop_dll_path("Microsoft.Web.WebView2.WinForms.dll"))
        # pythonnet creates these modules dynamically when the assemblies load.
        from Microsoft.Web.WebView2.Core import CoreWebView2WebResourceContext  # pyright: ignore[reportMissingImports]
        from Microsoft.Web.WebView2.WinForms import WebView2  # pyright: ignore[reportMissingImports]
        from System import Array, Byte  # pyright: ignore[reportMissingImports]
        from System.IO import MemoryStream  # pyright: ignore[reportMissingImports]
        from System.Windows.Forms import Control, DockStyle  # pyright: ignore[reportMissingImports]
        from ctypes import wintypes

        super().__init__(parent)
        self._on_error = on_error
        self._on_context_menu = on_context_menu
        self._Array, self._Byte, self._MemoryStream = Array, Byte, MemoryStream
        self._resource_context = CoreWebView2WebResourceContext.All
        self._document_url = None
        self._document = b""
        self._resources = {}
        self._ready = False
        self._generation = 0
        self._navigation_id = None
        arch = platform.machine().lower()
        if ctypes.sizeof(ctypes.c_void_p) == 4:
            arch = "x86"
        elif arch in ("arm64", "aarch64"):
            arch = "arm64"
        else:
            arch = "x64"
        self._dll_directory = os.add_dll_directory(interop_dll_path(f"win-{arch}"))
        self._user32 = ctypes.WinDLL("user32", use_last_error=True)
        self._user32.SetParent.argtypes = [wintypes.HWND, wintypes.HWND]
        self._user32.SetParent.restype = wintypes.HWND
        self._user32.MoveWindow.argtypes = [
            wintypes.HWND, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            wintypes.BOOL,
        ]
        self._user32.MoveWindow.restype = wintypes.BOOL
        self._control = Control()
        self._web = WebView2()
        self._control.Controls.Add(self._web)
        self._web.Dock = DockStyle.Fill
        self._handle = int(str(self._control.Handle))
        ctypes.set_last_error(0)
        if not self._user32.SetParent(self._handle, self.winfo_id()):
            error = ctypes.get_last_error()
            if error:
                raise ctypes.WinError(error)
        self.bind("<Configure>", self._resize)
        self._web.CoreWebView2InitializationCompleted += self._initialized
        self._web.EnsureCoreWebView2Async(None)

    def _resize(self, event):
        if not self._user32.MoveWindow(
            self._handle, 0, 0, max(1, event.width), max(1, event.height), True
        ):
            raise ctypes.WinError(ctypes.get_last_error())

    def _initialized(self, sender, args):
        if not args.IsSuccess:
            self._on_error(str(args.InitializationException))
            return
        core = sender.CoreWebView2
        settings = core.Settings
        settings.IsScriptEnabled = False
        settings.IsWebMessageEnabled = False
        settings.AreDefaultScriptDialogsEnabled = False
        settings.AreDevToolsEnabled = False
        core.AddWebResourceRequestedFilter(self.ORIGIN + "*", self._resource_context)
        core.WebResourceRequested += self._resource_requested
        core.NavigationStarting += self._navigation_starting
        core.NavigationCompleted += self._navigation_completed
        core.NewWindowRequested += self._new_window_requested
        core.ContextMenuRequested += self._context_menu_requested
        self._ready = True
        if self._document_url:
            core.Navigate(self._document_url)

    def _resource_requested(self, sender, args):
        url = str(args.Request.Uri)
        if url == self._document_url:
            data, content_type, status, reason = self._document, "text/html; charset=utf-8", 200, "OK"
        elif url in self._resources:
            content_type, data = self._resources[url]
            status, reason = 200, "OK"
        else:
            data, content_type, status, reason = b"", "text/plain", 404, "Not Found"
        stream = self._MemoryStream(self._Array[self._Byte](data))
        headers = (
            f"Content-Type: {content_type}\r\n"
            "Cache-Control: no-store\r\n"
            "Content-Security-Policy: default-src 'none'; "
            "img-src data: http: https:; style-src 'unsafe-inline' http: https:; "
            "font-src data: http: https:; media-src data: http: https:; "
            "base-uri 'none'; form-action 'none'; frame-src 'none'\r\n"
        )
        args.Response = sender.Environment.CreateWebResourceResponse(
            stream, status, reason, headers
        )

    def _navigation_starting(self, _sender, args):
        url = str(args.Uri)
        if url == self._document_url:
            self._navigation_id = args.NavigationId
            return
        if url == "about:blank":
            return
        args.Cancel = True
        if args.IsUserInitiated and urlparse(url).scheme.lower() in ("http", "https", "mailto"):
            webbrowser.open(url)

    def _navigation_completed(self, _sender, args):
        if args.IsSuccess or args.NavigationId != self._navigation_id:
            return
        if str(args.WebErrorStatus) == "OperationCanceled":
            return
        generation = self._generation
        error = str(args.WebErrorStatus)

        def report_error():
            if generation == self._generation and self.winfo_exists():
                self._on_error(error)

        self.after(0, report_error)

    def _new_window_requested(self, _sender, args):
        args.Handled = True
        url = str(args.Uri)
        if urlparse(url).scheme.lower() in ("http", "https", "mailto"):
            webbrowser.open(url)

    def _context_menu_requested(self, sender, args):
        args.Handled = True
        x, y = int(args.Location.X), int(args.Location.Y)
        generation = self._generation
        script = (
            "(() => { const e = document.elementFromPoint("
            f"{x}, {y}); const img = e && e.closest('img'); "
            "return img ? Array.from(document.images).indexOf(img) : -1; })()"
        )
        task = sender.ExecuteScriptAsync(script)

        def finish():
            if generation != self._generation or not self.winfo_exists():
                return
            if not task.IsCompleted:
                self.after(20, finish)
                return
            if task.IsFaulted:
                self._root().report_callback_exception(
                    RuntimeError, RuntimeError(str(task.Exception)), None
                )
                return
            ordinal = json.loads(str(task.Result))
            self._on_context_menu(
                self.winfo_rootx() + x, self.winfo_rooty() + y,
                ordinal if isinstance(ordinal, int) and ordinal >= 0 else None,
            )

        self.after(20, finish)

    def show_html(self, html, resources=None):
        self._generation += 1
        self._document = html.encode("utf-8")
        self._document_url = self.ORIGIN + uuid.uuid4().hex
        self._resources = resources or {}
        if self._ready:
            self._web.CoreWebView2.Navigate(self._document_url)

    def clear(self):
        self._generation += 1
        self._navigation_id = None
        self._document_url = None
        self._document = b""
        self._resources = {}
        if self._ready:
            self._web.CoreWebView2.Navigate("about:blank")

    def destroy(self):
        self._generation += 1
        self._web.Dispose()
        self._control.Dispose()
        self._dll_directory.close()
        super().destroy()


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
        self.show_attachment_preview_var = tk.BooleanVar(value=True)
        self.edit_body_var = tk.BooleanVar(value=False)
        self._drop_windows = []
        self._drop_callback = None
        self._loading_queue = Queue()
        self._loading_token = 0
        self._selection_after_id = None
        self._body_render_after_id = None
        self._body_render_token = 0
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
                "btn_import_html": "Import HTML…",
                "btn_save_selected": "Save selected EML…",
                "btn_save_menu": "Save…",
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
                "btn_show_att": "Manage attachments (0)",
                "btn_show_att_n": "Manage attachments ({n})",
                "attachment_preview_heading": "Attachments",
                "msg_att_preview_unavailable": (
                    "Preview not available for {type}. Use Manage attachments to open or save it."
                ),
                "btn_save_images": "Save images ({n})",
                "btn_add_att": "Add attachments…",
                "msg_embed_images_err": "Could not embed image attachments in {name}:\n{err}",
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
                "dlg_import_html": "Select an HTML file",
                "msg_import_html_confirm": (
                    "Replace the selected message body with this HTML file?"
                ),
                "msg_import_html_err": "Could not import the HTML file:\n{err}",
                "btn_save_html": "Save selected HTML…",
                "dlg_save_html": "Save HTML file as",
                "dlg_save_multi_html": "Choose destination folder for selected HTML files",
                "msg_saved_html_multi": (
                    "Saved {saved} HTML file(s), skipped {skipped} message(s) without HTML, to:\n{folder}"
                ),
                "ft_html": "HTML files",
                "chk_show_html": "Show HTML formatting",
                "frame_headers": "Headers (double-click Value to edit)",
                "col_field": "Field",
                "col_value": "Value",
                "frame_body": "Message body",
                "chk_attachment_preview": "Show attachments",
                "msg_local_images_failed": "Local images unavailable or unsupported: {n}",
                "msg_att_preview_error": "Text attachment could not be decoded: {err}",
                "btn_apply_body": "Apply body changes",
                "btn_cancel_body": "Cancel",
                "btn_edit_body": "Edit text",
                "btn_view_body": "View message",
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
                "msg_webview_err": (
                    "The HTML browser could not be started:\n{err}\n\n"
                    "The basic HTML view will be used instead. Install the dependencies "
                    "from requirements-eml-editor.txt and the WebView2 runtime."
                ),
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
                "btn_import_html": "Tuo HTML…",
                "btn_save_selected": "Tallenna valitut EML…",
                "btn_save_menu": "Tallenna…",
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
                    "Voit tallentaa valitut EML-tiedostot yläpalkista tai hallita liitteitä Hallitse liitteitä -napista."
                ),
                "btn_show_att": "Hallitse liitteitä (0)",
                "btn_show_att_n": "Hallitse liitteitä ({n})",
                "attachment_preview_heading": "Liitteet",
                "msg_att_preview_unavailable": (
                    "Esikatselu ei ole käytettävissä ({type}). Avaa tai tallenna liite Hallitse liitteitä -painikkeesta."
                ),
                "btn_save_images": "Tallenna kuvat ({n})",
                "btn_add_att": "Lisää liitteitä…",
                "msg_embed_images_err": "Kuvaliitteiden upottaminen viestiin {name} epäonnistui:\n{err}",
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
                "dlg_import_html": "Valitse HTML-tiedosto",
                "msg_import_html_confirm": (
                    "Korvataanko valitun viestin sisältö tällä HTML-tiedostolla?"
                ),
                "msg_import_html_err": "HTML-tiedoston tuonti epäonnistui:\n{err}",
                "btn_save_html": "Tallenna valitut HTML…",
                "dlg_save_html": "Tallenna HTML-tiedosto nimellä",
                "dlg_save_multi_html": "Valitse kansio valittujen HTML-tiedostojen tallennukseen",
                "msg_saved_html_multi": (
                    "Tallennettu {saved} HTML-tiedostoa, ohitettu {skipped} viestiä ilman HTML-sisältöä kansioon:\n{folder}"
                ),
                "ft_html": "HTML-tiedostot",
                "chk_show_html": "Näytä HTML-muotoilu",
                "frame_headers": "Otsikkotiedot (kaksoisklikkaa arvoa muokataksesi)",
                "col_field": "Kenttä",
                "col_value": "Arvo",
                "frame_body": "Viestin sisältö (Body)",
                "chk_attachment_preview": "Näytä liitteet",
                "msg_local_images_failed": "Paikallisia kuvia ei voitu näyttää: {n}",
                "msg_att_preview_error": "Tekstiliitettä ei voitu purkaa: {err}",
                "btn_apply_body": "Hyväksy tekstin muutokset",
                "btn_cancel_body": "Peruuta",
                "btn_edit_body": "Muokkaa tekstiä",
                "btn_view_body": "Näytä viesti",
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
                "msg_webview_err": (
                    "HTML-selainta ei voitu käynnistää:\n{err}\n\n"
                    "Käytetään sen sijaan HTML-perusnäkymää. Asenna riippuvuudet "
                    "tiedostosta requirements-eml-editor.txt ja WebView2-ajoympäristö."
                ),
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
        self.import_html_btn.config(text=self.tr("btn_import_html"))
        self.save_one_btn.config(text=self.tr("btn_save_menu"))
        self.save_menu.entryconfigure(0, label=self.tr("btn_save_selected"))
        self.save_menu.entryconfigure(1, label=self.tr("btn_save_html"))
        self._update_save_menu_state()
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
        self.html_check.config(text=self.tr("chk_show_html"))

        self.headers_frame.config(text=self.tr("frame_headers"))
        self.headers_tree.heading("field", text=self.tr("col_field"))
        self.headers_tree.heading("value", text=self.tr("col_value"))

        self.body_frame.config(text=self.tr("frame_body"))
        self.attachment_preview_check.config(text=self.tr("chk_attachment_preview"))
        self.apply_body_btn.config(text=self.tr("btn_apply_body"))
        self.cancel_body_btn.config(text=self.tr("btn_cancel_body"))
        self.edit_body_btn.config(
            text=self.tr("btn_view_body" if self.edit_body_var.get() else "btn_edit_body")
        )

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
        self._loading_token += 1
        self._cancel_body_render()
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
                eml_paths.extend(
                    item for item in p.rglob("*")
                    if item.is_file() and item.suffix.lower() == ".eml"
                )
            elif p.is_file() and p.suffix.lower() == ".eml":
                eml_paths.append(p)

        eml_paths = sorted(
            dict.fromkeys(eml_paths),
            key=lambda path: str(path).casefold(),
        )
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

        self.import_html_btn = ttk.Button(
            toolbar,
            text=self.tr("btn_import_html"),
            command=self._import_html_into_message,
            state=tk.DISABLED,
        )
        self.import_html_btn.pack(side=tk.LEFT, padx=(0, 6))

        ttk.Separator(toolbar, orient=tk.VERTICAL).pack(side=tk.LEFT, fill=tk.Y, padx=6)

        self.save_one_btn = ttk.Menubutton(
            toolbar, text=self.tr("btn_save_menu"), state=tk.DISABLED
        )
        self.save_one_btn.pack(side=tk.LEFT, padx=(0, 6))
        self.save_menu = tk.Menu(self.save_one_btn, tearoff=False)
        self.save_menu.add_command(
            label=self.tr("btn_save_selected"), command=self.save_selected_eml
        )
        self.save_menu.add_command(
            label=self.tr("btn_save_html"), command=self._save_html
        )
        self.save_one_btn.config(menu=self.save_menu)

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
        self.message_listbox.bind("<<ListboxSelect>>", self._schedule_message_selection)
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

        self.edit_body_btn = ttk.Button(
            body_toolbar, command=self._toggle_shortcut_edit, state=tk.DISABLED
        )
        self.edit_body_btn.pack(side=tk.LEFT, padx=(0, 4))

        self.apply_body_btn = ttk.Button(
            body_toolbar, command=self._apply_body_changes, state=tk.DISABLED
        )
        self.apply_body_btn.pack(side=tk.LEFT, padx=(0, 4))

        self.cancel_body_btn = ttk.Button(
            body_toolbar, command=self._cancel_body_changes, state=tk.DISABLED
        )
        self.cancel_body_btn.pack(side=tk.LEFT)

        self.attachment_preview_check = ttk.Checkbutton(
            body_toolbar,
            variable=self.show_attachment_preview_var,
            command=self._refresh_body_view,
            state=tk.DISABLED,
        )
        self.attachment_preview_check.pack(side=tk.LEFT, padx=(8, 0))

        local_image_status_bar = ttk.Frame(self.body_frame)
        local_image_status_bar.pack(fill=tk.X, pady=(0, 4))
        self.local_image_status = ttk.Label(
            local_image_status_bar, foreground="#a03030"
        )

        self.body_inner = ttk.Frame(self.body_frame)
        self.body_inner.pack(fill=tk.BOTH, expand=True)

        self.body_text = tk.Text(
            self.body_inner, wrap=tk.WORD, state=tk.DISABLED, padx=8, pady=8, undo=True
        )
        self._init_text_tags()

        self.body_scroll = ttk.Scrollbar(
            self.body_inner, orient=tk.VERTICAL, command=self.body_text.yview
        )
        self.body_text.configure(yscrollcommand=self.body_scroll.set)
        self.body_text.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        self.body_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.body_text._body_right_click = self._on_body_right_click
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
            (self.import_html_btn, "page"),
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

    def _schedule_message_selection(self, _event=None):
        self._cancel_body_render()
        if self._selection_after_id is not None:
            try:
                self.root.after_cancel(self._selection_after_id)
            except tk.TclError:
                pass
        self._selection_after_id = self.root.after(
            75,
            lambda: self._run_scheduled_message_selection(),
        )

    def _run_scheduled_message_selection(self):
        self._selection_after_id = None
        self._on_message_selected()

    def _update_save_menu_state(self):
        indexes = self._selected_indexes()
        self.save_one_btn.config(state=tk.NORMAL if indexes else tk.DISABLED)
        self.import_html_btn.config(
            state=tk.NORMAL if len(indexes) == 1 else tk.DISABLED
        )
        self.save_menu.entryconfigure(
            0, state=tk.NORMAL if indexes else tk.DISABLED
        )
        has_html = bool(self.current_html) if len(indexes) == 1 else any(
            self._message_has_html(self.messages[idx]["message"])
            for idx in indexes
        )
        self.save_menu.entryconfigure(
            1, state=tk.NORMAL if has_html else tk.DISABLED
        )

    @staticmethod
    def _message_has_html(message):
        return any(
            not part.is_multipart()
            and part.get_content_type() == "text/html"
            and part.get_content_disposition() != "attachment"
            and not part.get_filename()
            for part in message.walk()
        )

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
            folder_path = Path(folder)
            paths = sorted(
                (
                    path for path in folder_path.rglob("*")
                    if path.is_file() and path.suffix.lower() == ".eml"
                ),
                key=lambda path: str(path).casefold(),
            )
            if not paths:
                messagebox.showinfo(
                    self.tr("msg_no_files_title"), self.tr("msg_no_files_body")
                )
                return
            self._load_paths(paths, append=False)

    def _load_paths(self, paths, append=False):
        total_to_load = len(paths)
        self._loading_token += 1
        loading_token = self._loading_token
        loading_queue = Queue()
        self._loading_queue = loading_queue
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

        def worker():
            batch = []
            for processed, path in enumerate(paths, start=1):
                norm = os.path.normcase(os.path.abspath(str(path)))
                if norm in known_paths:
                    if processed % 50 == 0 or processed == total_to_load:
                        loading_queue.put(("progress", processed, total_to_load))
                    continue
                try:
                    with open(path, "rb") as f:
                        msg = BytesParser(policy=policy.default).parse(f)
                    known_paths.add(norm)
                except Exception as e:
                    loading_queue.put(("error", path.name, str(e)))
                    continue
                try:
                    embedded = self._embed_image_attachments_in_message(msg)
                except (OSError, UnicodeDecodeError, LookupError, TypeError, ValueError) as err:
                    loading_queue.put(("embed_error", path.name, str(err)))
                    embedded = None
                batch.append((path, embedded or msg, embedded is not None))

                if processed % 50 == 0 or processed == total_to_load:
                    if batch:
                        loading_queue.put(("batch", batch))
                        batch = []
                    loading_queue.put(("progress", processed, total_to_load))

            if batch:
                loading_queue.put(("batch", batch))
            loading_queue.put(("done",))

        threading.Thread(target=worker, daemon=True, name="EML loader").start()
        self._drain_loading_queue(
            loading_token, loading_queue, append, first_new_index
        )

    def _drain_loading_queue(
        self, loading_token, loading_queue, append=False, first_new_index=0
    ):
        if loading_token != self._loading_token:
            return

        while True:
            try:
                event = loading_queue.get_nowait()
            except Empty:
                break

            kind = event[0]
            if kind == "batch":
                for path, msg, edited in event[1]:
                    item = {
                        "path": path, "message": msg, "edited": edited,
                        "_embedded_checked_message": msg,
                    }
                    has_mime_attachment = any(
                        not part.is_multipart()
                        and (
                            part.get_content_disposition() == "attachment"
                            or bool(part.get_filename())
                        )
                        for part in msg.walk()
                    )
                    item["_att_cache"] = (msg, has_mime_attachment)
                    self.messages.append(item)
            elif kind == "progress":
                self._update_loading_counter(event[1], event[2])
            elif kind == "error":
                messagebox.showerror(
                    self.tr("msg_err_title"),
                    self.tr("msg_err_read", name=event[1], err=event[2]),
                )
            elif kind == "embed_error":
                messagebox.showerror(
                    self.tr("msg_err_title"),
                    self.tr("msg_embed_images_err", name=event[1], err=event[2]),
                )
            elif kind == "done":
                self._refresh_list_labels()
                self._update_loaded_counter()
                self._update_edited_counter()
                if not append and self._visible_indexes:
                    self.message_listbox.selection_set(0)
                elif append:
                    new_row = next(
                        (
                            row
                            for row, idx in enumerate(self._visible_indexes)
                            if idx >= first_new_index
                        ),
                        None,
                    )
                    if new_row is not None:
                        self.message_listbox.selection_clear(0, tk.END)
                        self.message_listbox.selection_set(new_row)
                        self.message_listbox.see(new_row)
                self._on_message_selected()
                return

        self.root.after(
            25,
            lambda: self._drain_loading_queue(
                loading_token, loading_queue, append, first_new_index
            ),
        )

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
        if cached and cached[0] is msg and cached[1]:
            return True
        parts = [part for part in msg.walk() if not part.is_multipart()]
        known_no_mime = bool(cached and cached[0] is msg and not cached[1])
        result = False if known_no_mime else any(
            part.get_content_disposition() == "attachment" or part.get_filename()
            for part in parts
        )
        if not result:
            for part in parts:
                ctype = part.get_content_type()
                if ctype in ("application/x-uuencode", "text/x-uuencode"):
                    content = part.get_content()
                    if isinstance(content, bytes):
                        content = content.decode("latin1", errors="replace")
                elif ctype == "text/plain":
                    content = part.get_content()
                    if not isinstance(content, str) or "begin " not in content:
                        continue
                else:
                    continue
                if isinstance(content, str) and decode_uuencode_blocks(content)[1]:
                    result = True
                    break
        item["_att_cache"] = (msg, result)
        return result

    def _count_attachments(self, item):
        """Counts attachments without decoding payloads for the multi-selection summary."""
        msg = item["message"]
        cached = item.get("_att_count_cache")
        if cached and cached[0] is msg:
            return cached[1]

        count = 0
        for part in msg.walk():
            if part.is_multipart():
                continue
            ctype = part.get_content_type()
            if part.get_content_disposition() == "attachment" or part.get_filename():
                count += 1
                continue
            if ctype in ("application/x-uuencode", "text/x-uuencode"):
                raw = part.get_payload(decode=True)
                if isinstance(raw, bytes):
                    raw = raw.decode("latin1", errors="replace")
                if isinstance(raw, str):
                    count += len(decode_uuencode_blocks(raw)[1])
            elif ctype == "text/plain":
                content = part.get_content()
                if isinstance(content, str) and "begin " in content:
                    count += len(decode_uuencode_blocks(content)[1])

        item["_att_count_cache"] = (msg, count)
        return count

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
            mark = "* " if item["edited"] else ""
            has_att = self._has_attachments(item)
            if has_att:
                mark += "◈ "
            subject = msg.get("Subject", self.tr("no_subject"))
            sender = msg.get("From", self.tr("unknown_sender"))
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
        self._cancel_body_render()
        self.local_image_status.pack_forget()
        if self._selection_after_id is not None:
            self.root.after_cancel(self._selection_after_id)
            self._selection_after_id = None
        indexes = self._selected_indexes()
        if len(indexes) == 1:
            item = self.messages[indexes[0]]
            msg = item["message"]
            if item.get("_embedded_checked_message") is not msg:
                try:
                    embedded = self._embed_image_attachments_in_message(msg)
                except (OSError, UnicodeDecodeError, LookupError, TypeError, ValueError) as err:
                    messagebox.showerror(
                        self.tr("msg_err_title"),
                        self.tr("msg_embed_images_err", name=item["path"].name, err=err),
                    )
                else:
                    if embedded is not None:
                        item["message"] = embedded
                        item["edited"] = True
                        item.pop("_body_cache", None)
                        self._refresh_list_labels()
                        self._update_edited_counter()
                item["_embedded_checked_message"] = item["message"]
        self.edit_body_btn.config(state=tk.NORMAL if len(indexes) == 1 else tk.DISABLED)
        self.attachment_preview_check.config(
            state=tk.NORMAL if len(indexes) == 1 else tk.DISABLED
        )
        self._update_save_menu_state()
        self._update_message_status(indexes)
        self._update_loaded_counter()

        if not indexes:
            self.current_attachments = []
            self.current_text = None
            self.current_html = None
            self.attachments_btn.config(
                text=self.tr("btn_show_att"), state=tk.DISABLED
            )
            self.images_btn.config(
                text=self.tr("btn_save_images", n=0), state=tk.DISABLED
            )
            self.browser_btn.config(state=tk.DISABLED)
            self.summary_label.config(text="")
            self.headers_tree.delete(*self.headers_tree.get_children())
            self._set_body_readonly_mode()
            self.body_text.config(state=tk.NORMAL)
            self.body_text.delete("1.0", tk.END)
            self.body_text.config(state=tk.DISABLED)
            return

        # Multi-selection (2 or more messages selected)
        if len(indexes) > 1:
            att_count = sum(
                self._count_attachments(self.messages[idx])
                for idx in indexes
            )
            self.current_attachments = []

            self.attachments_btn.config(
                text=self.tr("btn_show_att_n", n=att_count),
                state=tk.NORMAL if att_count > 0 else tk.DISABLED,
            )
            self.images_btn.config(
                text=self.tr("btn_save_images", n=0), state=tk.DISABLED
            )
            self.browser_btn.config(state=tk.DISABLED)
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

        body_cache = item.get("_body_cache")
        if body_cache and body_cache[0] is msg:
            cached = body_cache[1]
            self.current_attachments = cached["attachments"]
            self.current_text = cached["text"]
            self.current_html = cached["html"]
            self.current_extra_images = cached["extra_images"]
            self.current_body_extra_images = cached["body_extra_images"]

            count = len(self.current_attachments)
            self.attachments_btn.config(
                text=self.tr("btn_show_att_n", n=count),
                state=tk.NORMAL,
            )
            image_count = cached["image_count"]
            self.images_btn.config(
                text=self.tr("btn_save_images", n=image_count),
                state=tk.NORMAL if self._image_actions_available(image_count) else tk.DISABLED,
            )
            self.browser_btn.config(
                state=tk.NORMAL if self.current_html else tk.DISABLED
            )
            self.summary_label.config(text="")
            self.edit_body_var.set(not (
                self.current_html or self.current_body_extra_images or self.current_attachments
            ))
            self._update_save_menu_state()
            self._toggle_body_edit_mode()
            return

        self.current_attachments = []
        plain_parts = []
        html_parts = []
        inline_images = {}
        all_images = []
        content_locations = [
            str(part.get("Content-Location") or "").strip()
            for part in msg.walk()
            if not part.is_multipart() and part.get_content_maintype() == "image"
        ]

        for part_index, part in enumerate(msg.walk()):
            if part.is_multipart():
                continue

            ctype = part.get_content_type()
            filename = part.get_filename()

            content_id = str(part.get("Content-ID") or "").strip().strip("<>")
            content_location = str(part.get("Content-Location") or "").strip()
            disposition = part.get_content_disposition()
            guessed_type = mimetypes.guess_type(filename or "")[0] or ""
            may_be_image = (
                ctype.startswith("image/")
                or disposition == "inline"
                or content_id
                or content_location
                or guessed_type.startswith("image/")
            )
            payload = self._decode_image_payload(part) if may_be_image else b""
            image_ctype = (
                self._get_image_content_type(part, payload) if may_be_image else None
            )
            if image_ctype and payload:
                image_value = (image_ctype, payload)
                if (
                    ctype.startswith("image/")
                    or disposition == "inline"
                    or content_id
                    or content_location
                    or filename
                ):
                    if content_id:
                        inline_images[content_id] = image_value
                        inline_images[Path(content_id).name] = image_value
                    if filename:
                        inline_images[filename] = image_value
                        inline_images[Path(filename).name] = image_value
                    if content_location:
                        inline_images[content_location] = image_value
                        inline_images[Path(urlparse(content_location).path).name] = image_value
                all_images.append(
                    (content_id, filename or "", payload, disposition == "attachment" or bool(filename))
                )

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

            if disposition == "attachment" or filename:
                self.current_attachments.append(
                    {
                        "filename": filename or "unnamed_attachment.bin",
                        "data": payload if may_be_image else part.get_payload(decode=True) or b"",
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
        # Images already referenced in HTML are embedded; unreferenced image parts are shown below the body.
        html_lower = (self.current_html or "").casefold()
        self.current_extra_images = []
        self.current_body_extra_images = []
        seen_extra_images = set()
        seen_body_extra_images = set()
        for cid, name, data, is_attachment in all_images:
            identity = (len(data), data[:64])
            refs = []
            if cid:
                refs.extend((cid, f"cid:{cid}", Path(cid).name))
            if name:
                refs.extend((name, Path(name).name))

            image_data = base64.b64encode(data).decode("ascii")
            if image_data in (self.current_html or "") or any(
                ref and ref.casefold() in html_lower for ref in refs
            ):
                continue

            if identity not in seen_extra_images:
                seen_extra_images.add(identity)
                self.current_extra_images.append((name, data))
            if identity not in seen_body_extra_images:
                seen_body_extra_images.add(identity)
                self.current_body_extra_images.append((name, data))
        if self.current_html and inline_images:
            self.current_html = self._embed_cid_images(self.current_html, inline_images)

        count = len(self.current_attachments)
        self.attachments_btn.config(
            text=self.tr("btn_show_att_n", n=count),
            state=tk.NORMAL,
        )
        image_count = self._saveable_image_count()
        self.images_btn.config(
            text=self.tr("btn_save_images", n=image_count),
            state=tk.NORMAL if self._image_actions_available(image_count) else tk.DISABLED,
        )
        self.browser_btn.config(
            state=tk.NORMAL if self.current_html else tk.DISABLED
        )
        self._update_save_menu_state()

        self.summary_label.config(text="")
        # HTML messages open in the rendered view (with embedded images); plain text opens editable
        self.edit_body_var.set(not (
            self.current_html or self.current_body_extra_images or self.current_attachments
        ))
        self._toggle_body_edit_mode()
        item["_body_cache"] = (
            msg,
            {
                "attachments": self.current_attachments,
                "text": self.current_text,
                "html": self.current_html,
                "extra_images": self.current_extra_images,
                "body_extra_images": self.current_body_extra_images,
                "image_count": image_count,
            },
        )

    @staticmethod
    def _normalize_image_key(value):
        """Normalizes CID, filename and Content-Location values used in HTML image src."""
        if not value:
            return ""
        value = unescape(unquote(str(value))).strip().strip("<>")
        if value.lower().startswith("cid:"):
            value = value[4:].strip()
        return value.casefold()

    @staticmethod
    def _sniff_image_content_type(filename, data):
        """Guesses an image type even when Outlook sends it as application/octet-stream."""
        if not data:
            return None
        if data.startswith(b"\x89PNG\r\n\x1a\n"):
            return "image/png"
        if data.startswith(b"\xff\xd8\xff"):
            return "image/jpeg"
        if data.startswith((b"GIF87a", b"GIF89a")):
            return "image/gif"
        if data.startswith(b"BM"):
            return "image/bmp"
        if data.startswith(b"RIFF") and data[8:12] == b"WEBP":
            return "image/webp"
        if data.startswith((b"<svg", b"<?xml")) or b"<svg" in data[:512]:
            return "image/svg+xml"
        guessed = mimetypes.guess_type(filename or "")[0]
        return guessed if guessed and guessed.startswith("image/") else None

    @classmethod
    def _get_image_content_type(cls, part, data):
        ctype = part.get_content_type()
        if ctype.startswith("image/"):
            return ctype
        return cls._sniff_image_content_type(part.get_filename() or "", data)

    @classmethod
    def _decode_image_payload(cls, part):
        try:
            payload = part.get_payload(decode=True)
        except (LookupError, UnicodeDecodeError, ValueError, TypeError, binascii.Error):
            payload = None
        if isinstance(payload, bytes):
            return payload
        raw = part.get_payload()
        if isinstance(raw, str):
            try:
                return base64.b64decode(raw, validate=False)
            except (binascii.Error, ValueError):
                return raw.encode("latin1", errors="replace")
        return b""

    @staticmethod
    def _embed_cid_images(html, images):
        """Replaces cid: references with data: URIs so the viewer and browser can show them."""
        lowered = {
            EmlEditorApp._normalize_image_key(key): value
            for key, value in images.items()
        }

        def replace_reference(reference):
            normalized = EmlEditorApp._normalize_image_key(reference)
            found = lowered.get(normalized)
            if not found:
                path_name = Path(urlparse(normalized).path).name
                found = lowered.get(EmlEditorApp._normalize_image_key(path_name))
            if not found:
                return None
            ctype, data = found
            return f"data:{ctype};base64,{base64.b64encode(data).decode('ascii')}"

        attr_re = re.compile(
            r"""(<[^<>]*\b(?:src|href|poster|data-src|data-original)\s*=\s*)
               (?:"([^"]*)"|'([^']*)'|([^\s"'<>]+))""",
            re.I | re.DOTALL | re.VERBOSE,
        )

        def replace_attr(match):
            reference = next(
                group for group in match.groups()[1:] if group is not None
            )
            data_uri = replace_reference(reference)
            if data_uri is None:
                return match.group(0)
            return f'{match.group(1)}"{data_uri}"'

        html = attr_re.sub(replace_attr, html)

        css_re = re.compile(
            r"""url\(\s*(["']?)([^"')]+)\1\s*\)""",
            re.I,
        )

        def replace_css(match):
            data_uri = replace_reference(match.group(2).strip())
            if data_uri is None:
                return match.group(0)
            return f"url('{data_uri}')"

        return css_re.sub(replace_css, html)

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
        self.edit_body_btn.config(text=self.tr("btn_edit_body"))
        self.search_entry.config(state=tk.NORMAL)
        self.search_settings_btn.config(state=tk.NORMAL)
        self.body_text.config(state=tk.DISABLED, background="SystemWindow")
        self.apply_body_btn.config(state=tk.DISABLED)
        self.cancel_body_btn.config(state=tk.DISABLED)

    def _on_body_right_click(self, event):
        if self.edit_body_var.get() or len(self._selected_indexes()) != 1:
            return
        widget = event.widget
        index = widget.index(f"@{event.x},{event.y}")
        bbox = widget.bbox(index)
        on_image = bool(
            bbox
            and bbox[0] <= event.x <= bbox[0] + bbox[2]
            and bbox[1] <= event.y <= bbox[1] + bbox[3]
        )
        ordinal = (
            next(
                (
                    int(tag[4:])
                    for tag in widget.tag_names(index)
                    if re.fullmatch(r"img_\d+", tag)
                ),
                None,
            )
            if on_image
            else None
        )
        image_count = (
            len(re.findall(r"<img\b", self.current_html or "", re.I))
            if self.show_html_var.get() else 0
        )
        if ordinal is not None and ordinal >= image_count:
            ordinal = None
        self._show_image_actions_menu(event.x_root, event.y_root, ordinal)

    def _open_image_actions_menu_from_button(self):
        bbox = self.images_btn.winfo_rootx(), self.images_btn.winfo_rooty()
        self._show_image_actions_menu(
            bbox[0],
            bbox[1] + self.images_btn.winfo_height(),
            None,
        )

    def _attachment_image_data(self):
        return {
            attachment["data"]
            for attachment in self.current_attachments
            if attachment["data"]
        }

    def _image_actions_available(self, image_count):
        return bool(
            image_count
            or re.search(r"<img\b", self.current_html or "", re.I)
            or self.current_extra_images
        )

    @staticmethod
    def _is_attachment_image_source(src, attachment_data):
        if not src.lower().startswith("data:image/") or "," not in src:
            return False
        header, payload = src.split(",", 1)
        try:
            data = (
                base64.b64decode(unquote(payload))
                if ";base64" in header.lower()
                else unquote_to_bytes(payload)
            )
        except (binascii.Error, ValueError):
            return False
        return data in attachment_data

    def _saveable_image_count(self):
        html = self.current_html or ""
        attachment_data = self._attachment_image_data()
        count = 0
        for tag in re.finditer(r"<img\b[^>]*>", html, re.I):
            match = re.search(
                r"""(?<![\w-])(?:src|data-src|data-original)\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'<>]+))""",
                tag.group(0), re.I,
            )
            src = (
                unescape(next((value for value in match.groups() if value is not None), ""))
                if match else ""
            )
            if not self._is_attachment_image_source(src, attachment_data):
                count += 1
        for anchor in re.finditer(
            r"<a\b[^>]*\bhref\s*=\s*([\"'])(.*?)\1[^>]*>.*?</a>",
            html, re.I | re.DOTALL,
        ):
            href = unescape(anchor.group(2).strip())
            if re.search(r"<img\b", anchor.group(0), re.I):
                continue
            if (
                href.lower().startswith(("data:image/", "cid:", "file:"))
                or re.search(r"\.(?:png|jpe?g|gif|bmp|webp)(?:[?#].*)?$", href, re.I)
            ) and not self._is_attachment_image_source(href, attachment_data):
                count += 1
        return count + sum(
            1 for _, data in self.current_extra_images if data not in attachment_data
        )

    def _show_image_actions_menu(self, x_root, y_root, ordinal=None):
        has_remote = bool(
            self.current_html
            and re.search(r"""<img\b[^>]*\bsrc\s*=\s*["']?https?://""", self.current_html, re.I)
        )
        has_images = self._saveable_image_count() > 0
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
        """Saves message images, excluding image attachments."""
        folder = filedialog.askdirectory(title=self.tr("dlg_save_images"))
        if not folder:
            return
        folder = Path(folder)
        found = []  # (suggested name, content type, data)
        failed = 0
        attachment_data = self._attachment_image_data()

        image_sources = []
        for tag in re.finditer(r"<(?:img|a)\b[^>]*>", self.current_html or "", re.I):
            attr_match = re.search(
                r"""\b(?:src|href)\s*=\s*(["'])(.*?)\1""",
                tag.group(0),
                re.I | re.DOTALL,
            )
            if attr_match:
                image_sources.append(attr_match.group(2).strip().replace("&amp;", "&"))

        for number, src in enumerate(image_sources, 1):
            try:
                if src.lower().startswith("data:image/") and "," in src:
                    header, payload = src.split(",", 1)
                    ctype = header[5:].split(";")[0]
                    data = (
                        base64.b64decode(unquote(payload))
                        if ";base64" in header.lower()
                        else unquote_to_bytes(payload)
                    )
                    if data not in attachment_data:
                        found.append((f"image_{number}", ctype, data))
                elif src.lower().startswith(("http://", "https://")):
                    ctype, data = self._download_image(src)
                    if not ctype.startswith("image/"):
                        raise ValueError("not an image")
                    name = unquote(Path(src.split("?", 1)[0]).name)
                    if data not in attachment_data:
                        found.append((name or f"image_{number}", ctype, data))
            except (OSError, ValueError, binascii.Error):
                failed += 1

        for name, data in self.current_extra_images:
            if data in attachment_data:
                continue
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
                    image_payload = EmlEditorApp._decode_image_payload(image_part)
                    image_ctype = EmlEditorApp._get_image_content_type(image_part, image_payload)
                    if image_cid == cid and image_ctype:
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
        self._cancel_body_render()
        self.local_image_status.pack_forget()
        if len(self._selected_indexes()) != 1:
            self.attachment_preview_check.config(state=tk.DISABLED)
            self._set_body_readonly_mode()
            return

        self.attachment_preview_check.config(
            state=tk.DISABLED if self.edit_body_var.get() else tk.NORMAL
        )
        if self.edit_body_var.get():
            self.edit_body_btn.config(text=self.tr("btn_view_body"))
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

    @staticmethod
    def _replace_html_body(message, html):
        if not message.is_multipart():
            message.set_content(html, subtype="html")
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
            new_part.set_content(html, subtype="html")
            message.get_payload().insert(0, new_part)
            return

        first_parent, first_part = body_parts[0]
        first_part.set_content(html, subtype="html")
        for parent, part in body_parts[1:]:
            parent.get_payload().remove(part)

    def _import_html_into_message(self):
        indexes = self._selected_indexes()
        if len(indexes) != 1:
            return
        path = filedialog.askopenfilename(
            title=self.tr("dlg_import_html"),
            filetypes=[
                (self.tr("ft_html"), "*.html *.htm"),
                (self.tr("ft_all"), "*.*"),
            ],
        )
        if not path:
            return
        if not messagebox.askyesno(
            self.tr("btn_import_html"),
            self.tr("msg_import_html_confirm"),
            parent=self.root,
        ):
            return

        try:
            html = Path(path).read_text(encoding="utf-8-sig")
            updated = deepcopy(self.messages[indexes[0]]["message"])
            self._replace_html_body(updated, html)
        except (OSError, UnicodeDecodeError, LookupError, TypeError, ValueError) as err:
            messagebox.showerror(
                self.tr("msg_err_title"),
                self.tr("msg_import_html_err", err=err),
            )
            return

        item = self.messages[indexes[0]]
        item["message"] = updated
        item["edited"] = True
        self._refresh_list_labels()
        self._update_edited_counter()
        self._on_message_selected()

    def _attachment_preview_html(self):
        indexes = self._selected_indexes()
        if (
            len(indexes) != 1
            or not self.current_attachments
            or not self.show_attachment_preview_var.get()
        ):
            return ""

        parts = list(self.messages[indexes[0]]["message"].walk())
        previews = []
        for attachment in self.current_attachments:
            name, data = attachment["filename"], attachment["data"]
            part_index = attachment.get("part_index")
            part = (
                parts[part_index]
                if isinstance(part_index, int) and 0 <= part_index < len(parts)
                else None
            )
            ctype = part.get_content_type() if part and attachment["source"] == "MIME" else ""
            guessed_type = mimetypes.guess_type(name)[0] or ""
            image_type = self._sniff_image_content_type(name, data) or ctype
            content = ""
            if re.fullmatch(r"image/[a-z0-9.+-]+", image_type):
                data_uri = f"data:{image_type};base64,{base64.b64encode(data).decode('ascii')}"
                if self.show_html_var.get() and self.current_html and data_uri in self.current_html:
                    continue
                content = (
                    f'<div><img src="{data_uri}" alt="" '
                    'style="max-width:100%;height:auto"></div>'
                )
            elif ctype.startswith("text/") or (
                ctype in ("", "application/octet-stream")
                and guessed_type.startswith("text/")
            ):
                charset = (
                    part.get_content_charset()
                    if part and attachment["source"] == "MIME" else None
                )
                try:
                    text = data.decode(charset or "utf-8-sig")
                except (UnicodeDecodeError, LookupError) as err:
                    text = self.tr("msg_att_preview_error", err=err)
                content = f'<pre style="white-space:pre-wrap">{escape(text)}</pre>'
            else:
                file_type = ctype or guessed_type or "application/octet-stream"
                content = (
                    "<pre>"
                    + escape(
                        self.tr(
                            "msg_att_preview_unavailable",
                            type=file_type,
                        )
                    )
                    + "</pre>"
                )
            previews.append(f"<div>{content}</div>")
        if not previews:
            return ""
        heading = escape(self.tr("attachment_preview_heading"))
        return "<hr><h3>" + heading + "</h3><div>" + "".join(previews) + "</div>"

    def _prepare_local_image_html(self, html):
        loaded = {}
        blocked = 0

        def replace_tag(match):
            nonlocal blocked
            tag = match.group(0)
            source = re.search(
                r"""(?<![\w-])src\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'<>]+))""",
                tag, re.I,
            )
            if source is None:
                return tag
            value = unescape(next(group for group in source.groups() if group is not None)).strip()
            if not value.lower().startswith("file:"):
                return tag
            try:
                parsed = urlparse(value)
                url_path = parsed.path
                if parsed.netloc and parsed.netloc.lower() != "localhost":
                    url_path = "//" + parsed.netloc + url_path
                path = Path(os.path.abspath(url2pathname(url_path))).resolve(strict=True)
                if not path.is_file():
                    raise ValueError("not a regular file")
                if path not in loaded:
                    with path.open("rb") as image_file:
                        data = image_file.read(TkHTMLRenderer.MAX_REMOTE_IMAGE_BYTES + 1)
                    if len(data) > TkHTMLRenderer.MAX_REMOTE_IMAGE_BYTES:
                        raise ValueError("image is too large")
                    content_type = self._sniff_image_content_type(path.name, data)
                    if not content_type:
                        raise ValueError("not an image")
                    replacement = f"data:{content_type};base64,{base64.b64encode(data).decode('ascii')}"
                    loaded[path] = replacement
                replacement = loaded[path]
            except (OSError, RuntimeError, ValueError):
                blocked += 1
                return tag
            return tag[:source.start()] + f'src="{replacement}"' + tag[source.end():]

        html = re.sub(r"<img\b[^>]*>", replace_tag, html, flags=re.I)
        self.local_image_status.pack_forget()
        if blocked:
            self.local_image_status.config(
                text=self.tr("msg_local_images_failed", n=blocked), foreground="#a03030"
            )
            self.local_image_status.pack(side=tk.LEFT)
        return html

    def _refresh_body_view(self):
        if self.edit_body_var.get():
            return

        self._cancel_body_render()
        self.local_image_status.pack_forget()
        attachment_html = self._attachment_preview_html()
        self.body_text.config(state=tk.NORMAL)
        self.body_text.delete("1.0", tk.END)

        if self.show_html_var.get() and self.current_html:
            html = self._prepare_local_image_html(self.current_html)
            hidden_image_data = (
                set()
                if self.show_attachment_preview_var.get()
                else {attachment["data"] for attachment in self.current_attachments}
            )
            renderer = TkHTMLRenderer(self.body_text, hidden_image_data)
            self._render_html_chunks(renderer, html + attachment_html)
        elif self.current_text:
            self.body_text.insert("1.0", self.current_text.strip())
            if attachment_html:
                self._render_html_chunks(TkHTMLRenderer(self.body_text), attachment_html)
            else:
                self.body_text.config(state=tk.DISABLED)
        elif self.current_html:
            stripper = HTMLStripper()
            self._render_html_chunks(
                stripper, self.current_html, text_only=True, attachment_html=attachment_html
            )
        else:
            self.body_text.insert("1.0", self.tr("msg_no_text"))
            if attachment_html:
                self._render_html_chunks(TkHTMLRenderer(self.body_text), attachment_html)
            else:
                self.body_text.config(state=tk.DISABLED)

    def _cancel_body_render(self):
        self.body_text._body_render_token = getattr(
            self.body_text, "_body_render_token", 0
        ) + 1
        if self._body_render_after_id is not None:
            self.root.after_cancel(self._body_render_after_id)
            self._body_render_after_id = None

    def _render_html_chunks(self, parser, html, text_only=False, attachment_html=""):
        chunk_size = 8192
        position = 0
        render_token = getattr(self.body_text, "_body_render_token", 0)

        def render_next():
            nonlocal position
            self._body_render_after_id = None
            if getattr(self.body_text, "_body_render_token", 0) != render_token:
                return
            if not self.body_text.winfo_exists():
                return

            self.body_text.config(state=tk.NORMAL)
            try:
                if position < len(html):
                    end = min(position + chunk_size, len(html))
                    if parser.rawdata:
                        tag_end = html.find(">", end)
                        if tag_end != -1:
                            end = tag_end + 1
                    parser.feed(html[position:end])
                    position = end
                    self._body_render_after_id = self.root.after(1, render_next)
                    return

                parser.close()
                if text_only:
                    text = parser.get_text().strip()
                    self.body_text.delete("1.0", tk.END)
                    self.body_text.insert("1.0", text)
                    if attachment_html:
                        self._render_html_chunks(TkHTMLRenderer(self.body_text), attachment_html)
            finally:
                self.body_text.config(state=tk.DISABLED)

        render_next()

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
        indexes = self._selected_indexes()
        if not indexes:
            return

        if len(indexes) > 1:
            html_items = []
            try:
                for idx in indexes:
                    item = self.messages[idx]
                    html = self._html_from_message(item["message"])
                    if html:
                        html_items.append((item, html))
            except (LookupError, UnicodeDecodeError, ValueError, TypeError) as err:
                messagebox.showerror(
                    self.tr("msg_err_title"), self.tr("msg_save_err", err=err)
                )
                return

            if not html_items:
                return
            out_dir = filedialog.askdirectory(
                title=self.tr("dlg_save_multi_html")
            )
            if not out_dir:
                return
            try:
                for item, html in html_items:
                    src = item["path"]
                    dest = self._unique_dest_path(
                        out_dir, f"{src.stem}.html"
                    )
                    with open(dest, "w", encoding="utf-8", newline="") as f:
                        f.write(html)
            except OSError as err:
                messagebox.showerror(
                    self.tr("msg_err_title"), self.tr("msg_save_err", err=err)
                )
                return
            messagebox.showinfo(
                self.tr("msg_saved_title"),
                self.tr(
                    "msg_saved_html_multi",
                    saved=len(html_items),
                    skipped=len(indexes) - len(html_items),
                    folder=out_dir,
                ),
            )
            return

        if not self.current_html:
            return
        src = self.messages[indexes[0]]["path"]
        save_path = filedialog.asksaveasfilename(
            title=self.tr("dlg_save_html"),
            initialdir=str(src.parent),
            initialfile=f"{src.stem}.html",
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

    def _html_from_message(self, message):
        html_parts = []
        inline_images = {}
        for part in message.walk():
            if part.is_multipart():
                continue
            if (
                part.get_content_type() == "text/html"
                and part.get_content_disposition() != "attachment"
                and not part.get_filename()
            ):
                content = part.get_content()
                if isinstance(content, str) and content.strip():
                    html_parts.append(content)

            payload = self._decode_image_payload(part)
            image_ctype = self._get_image_content_type(part, payload)
            if not image_ctype or not payload:
                continue
            image_value = (image_ctype, payload)
            content_id = str(part.get("Content-ID") or "").strip().strip("<>")
            filename = part.get_filename()
            content_location = str(part.get("Content-Location") or "").strip()
            if content_id:
                inline_images[content_id] = image_value
                inline_images[Path(content_id).name] = image_value
            if filename:
                inline_images[filename] = image_value
                inline_images[Path(filename).name] = image_value
            if content_location:
                inline_images[content_location] = image_value
                inline_images[Path(urlparse(content_location).path).name] = image_value

        html = "\n".join(html_parts) or None
        if html and inline_images:
            return self._embed_cid_images(html, inline_images)
        return html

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

    def _attachment_list_item(self, attachment):
        size = self._format_size(len(attachment["data"]))
        tag = " [UUencode]" if attachment["source"] == "UUencode" else ""
        return f"{attachment['filename']} ({size}){tag}"

    def _image_attachment_payloads(self, message, attachments):
        parts = list(message.walk())
        images = []
        for attachment in attachments:
            data = attachment.get("data") or b""
            if not data:
                continue
            part_index = attachment.get("part_index")
            part = (
                parts[part_index]
                if isinstance(part_index, int) and 0 <= part_index < len(parts)
                else None
            )
            filename = attachment.get("filename") or ""
            content_type = (
                self._get_image_content_type(part, data)
                if part and attachment.get("source") == "MIME"
                else self._sniff_image_content_type(filename, data)
            )
            if not content_type or not content_type.startswith("image/"):
                continue

            references = set()
            if filename:
                references.update((filename, Path(filename).name))
            if part:
                content_id = str(part.get("Content-ID") or "").strip("<> ")
                if content_id:
                    references.update((content_id, f"cid:{content_id}", Path(content_id).name))
                content_location = str(part.get("Content-Location") or "").strip()
                if content_location:
                    references.add(content_location)
                    references.add(Path(urlparse(content_location).path).name)
            images.append((content_type, data, references))
        return images

    def _embed_image_attachments_in_message(self, message):
        attachments = self._extract_attachments_from_message(message)
        images = self._image_attachment_payloads(message, attachments)
        if not images:
            return None

        html_part = next(
            (
                part
                for part in message.walk()
                if not part.is_multipart()
                and part.get_content_type() == "text/html"
                and part.get_content_disposition() != "attachment"
                and not part.get_filename()
            ),
            None,
        )
        if html_part is not None:
            original_html = html_part.get_content()
        else:
            plain_part = next(
                (
                    part
                    for part in message.walk()
                    if not part.is_multipart()
                    and part.get_content_type() == "text/plain"
                    and part.get_content_disposition() != "attachment"
                    and not part.get_filename()
                ),
                None,
            )
            plain_text = plain_part.get_content() if plain_part else ""
            original_html = (
                "<html><body><pre style=\"white-space:pre-wrap\">"
                + escape(plain_text)
                + "</pre></body></html>"
            )

        image_references = {}
        for content_type, data, references in images:
            for reference in references:
                image_references[reference] = (content_type, data)
        html = self._embed_cid_images(original_html, image_references)

        image_sources = set()
        for tag_match in re.finditer(r"<img\b[^>]*>", html, re.I):
            source_match = re.search(
                r"""(?<![\w-])src\s*=\s*(?:"([^"]*)"|'([^']*)'|([^\s"'<>]+))""",
                tag_match.group(0),
                re.I,
            )
            if source_match:
                image_sources.add(
                    unescape(
                        next(group for group in source_match.groups() if group is not None)
                    ).strip()
                )

        tags = []
        for content_type, data, _ in images:
            data_uri = (
                f"data:{content_type};base64,"
                f"{base64.b64encode(data).decode('ascii')}"
            )
            if data_uri not in image_sources:
                tags.append(
                    f'<p><img src="{data_uri}" alt="" '
                    'style="max-width:100%;height:auto"></p>'
                )
                image_sources.add(data_uri)
        if tags:
            additions = "".join(tags)
            body_end = html.lower().rfind("</body>")
            html = (
                html + additions
                if body_end < 0
                else html[:body_end] + additions + html[body_end:]
            )

        if html == original_html:
            return None

        updated = deepcopy(message)
        parts = list(message.walk())
        updated_parts = list(updated.walk())
        if html_part is not None:
            updated_parts[parts.index(html_part)].set_content(html, subtype="html")
        elif plain_part is not None:
            updated_parts[parts.index(plain_part)].add_alternative(html, subtype="html")
        else:
            self._replace_html_body(updated, html)
        return updated

    def _open_attachment(self, attachment, parent=None):
        try:
            with tempfile.NamedTemporaryFile(
                suffix=Path(attachment["filename"]).suffix, delete=False
            ) as tmp:
                tmp.write(attachment["data"])
                tmp_path = tmp.name
            if os.name == "nt":
                os.startfile(tmp_path)
            else:
                subprocess.Popen(["xdg-open", tmp_path])
        except Exception as e:
            messagebox.showerror(
                self.tr("msg_err_title"),
                self.tr("msg_att_open_err", err=e),
                parent=parent or self.root,
            )

    def _open_attachments_dialog(self):
        indexes = self._selected_indexes()
        if len(indexes) > 1:
            self.current_attachments = []
            for idx in indexes:
                self.current_attachments.extend(
                    self._extract_attachments_from_message(
                        self.messages[idx]["message"], message_index=idx
                    )
                )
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
            att_listbox.insert(tk.END, self._attachment_list_item(att))

        att_listbox.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        att_listbox.selection_set(0)

        def refresh_list():
            att_listbox.delete(0, tk.END)
            for att in self.current_attachments:
                att_listbox.insert(tk.END, self._attachment_list_item(att))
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
            self._open_attachment(self.current_attachments[sel[0]], parent=dialog)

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
