import ctypes
import os
import tkinter as tk
from copy import deepcopy
from email import policy
from email.message import EmailMessage
from email.parser import BytesParser
from html.parser import HTMLParser
from pathlib import Path
from tkinter import filedialog, messagebox, ttk


class _HTMLTextExtractor(HTMLParser):
    BLOCK_TAGS = {
        "address", "article", "br", "div", "h1", "h2", "h3", "h4",
        "li", "p", "section", "tr",
    }

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.parts = []
        self.hidden_depth = 0

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style"):
            self.hidden_depth += 1
        elif tag in self.BLOCK_TAGS and self.parts and not self.parts[-1].endswith("\n"):
            self.parts.append("\n")

    def handle_endtag(self, tag):
        if tag in ("script", "style") and self.hidden_depth:
            self.hidden_depth -= 1
        elif tag in self.BLOCK_TAGS and self.parts and not self.parts[-1].endswith("\n"):
            self.parts.append("\n")

    def handle_data(self, data):
        if not self.hidden_depth:
            self.parts.append(data)


class EmlViewer:
    def __init__(self, root):
        self.root = root
        self.root.title("Simple EML Viewer")
        self.root.geometry("900x650")
        self.messages = []
        self.edited_message_indexes = set()
        self._loading_body = False
        self._drop_windows = []
        self._drop_callback = None
        self._build_ui()
        self.root.protocol("WM_DELETE_WINDOW", self._close)
        self.root.update_idletasks()
        self._enable_file_drop()
        self._bind_global_keys()

    def _bind_global_keys(self):
        self.root.bind("<Control-s>", lambda _e: self._save_attachment())
        self.root.bind("<Control-S>", lambda _e: self._save_all_attachments())
        self.root.bind("<Control-e>", lambda _e: self._show_attachment_folder())
        self.root.bind("<Control-E>", lambda _e: self._show_attachment_folder())
        self.root.bind("<Return>", lambda _e: self._view_and_open_attachments())
        self.root.bind("<Control-o>", lambda _e: self.open_file())
        self.root.bind("<Control-O>", lambda _e: self.open_file())
        self.root.bind("<Control-f>", lambda _e: self.search_entry.focus_set())
        self.root.bind("<Control-F>", lambda _e: self.search_entry.focus_set())

    def _build_ui(self):
        toolbar = ttk.Frame(self.root, padding=8)
        toolbar.pack(fill=tk.X)
        
        # EML file operations
        ttk.Button(toolbar, text="Open EML collection…", command=self.open_file).pack(side=tk.LEFT, padx=(0, 4))
        ttk.Button(toolbar, text="Save edited EML as…", command=self.save_as).pack(side=tk.LEFT, padx=(0, 4))
        ttk.Button(toolbar, text="Save all as series…", command=self.save_all_as).pack(side=tk.LEFT, padx=(0, 4))
        
        ttk.Separator(toolbar, orient=tk.VERTICAL).pack(side=tk.LEFT, padx=6, fill=tk.Y)
        
        # Attachment operations
        self.open_attachments_btn = ttk.Button(toolbar, text="Open attachments", command=self._view_and_open_attachments, state=tk.DISABLED)
        self.open_attachments_btn.pack(side=tk.LEFT)
        
        self.path_label = ttk.Label(toolbar, text="No message opened", anchor=tk.W)
        self.path_label.pack(side=tk.LEFT, padx=10, fill=tk.X, expand=True)

        search_frame = ttk.Frame(self.root, padding=(8, 0, 8, 8))
        search_frame.pack(fill=tk.X)
        ttk.Label(search_frame, text="Find in records:").pack(side=tk.LEFT, padx=(0, 6))
        self.search_entry = ttk.Entry(search_frame)
        self.search_entry.pack(side=tk.LEFT, fill=tk.X, expand=True)
        self.search_entry.bind("<Return>", lambda _event: self._find_message(1))
        self.search_entry.bind("<Shift-Return>", lambda _event: self._find_message(-1))
        ttk.Button(
            search_frame,
            text="Previous",
            command=lambda: self._find_message(-1),
        ).pack(side=tk.LEFT, padx=(6, 0))
        ttk.Button(
            search_frame,
            text="Next",
            command=lambda: self._find_message(1),
        ).pack(side=tk.LEFT, padx=(4, 0))
        self.search_status = ttk.Label(search_frame, text="", width=18, anchor=tk.W)
        self.search_status.pack(side=tk.LEFT, padx=(8, 0))

        messages_frame = ttk.LabelFrame(
            self.root,
            text="Messages",
            padding=6,
        )
        messages_frame.pack(fill=tk.X, padx=8, pady=(0, 8))
        self.message_list = tk.Listbox(messages_frame, height=4, exportselection=False)
        message_scroll = ttk.Scrollbar(
            messages_frame,
            orient=tk.VERTICAL,
            command=self.message_list.yview,
        )
        self.message_list.configure(yscrollcommand=message_scroll.set)
        self.message_list.pack(side=tk.LEFT, fill=tk.X, expand=True)
        message_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.message_list.bind("<<ListboxSelect>>", self._on_message_selected)
        self.message_list.bind("<Up>", lambda _e: self._select_prev_message())
        self.message_list.bind("<Down>", lambda _e: self._select_next_message())

        headers = ttk.LabelFrame(self.root, text="Message headers", padding=8)
        headers.pack(fill=tk.X, padx=8, pady=(0, 8))
        self.headers_table = ttk.Treeview(
            headers,
            columns=("field", "value"),
            show="headings",
            height=7,
        )
        self.headers_table.heading("field", text="Field")
        self.headers_table.heading("value", text="Value")
        self.headers_table.column("field", width=150, minwidth=100, stretch=False)
        self.headers_table.column("value", width=650, minwidth=200, stretch=True)
        headers_scroll = ttk.Scrollbar(
            headers,
            orient=tk.VERTICAL,
            command=self.headers_table.yview,
        )
        self.headers_table.configure(yscrollcommand=headers_scroll.set)
        self.headers_table.pack(side=tk.LEFT, fill=tk.X, expand=True)
        headers_scroll.pack(side=tk.RIGHT, fill=tk.Y)
        self.headers_table.bind("<Double-1>", self._edit_header_value)

        body_frame = ttk.LabelFrame(self.root, text="Message body", padding=6)
        body_frame.pack(fill=tk.BOTH, expand=True, padx=8, pady=(0, 8))
        self.body = tk.Text(body_frame, wrap=tk.WORD, state=tk.DISABLED)
        body_scroll = ttk.Scrollbar(body_frame, orient=tk.VERTICAL, command=self.body.yview)
        self.body.configure(yscrollcommand=body_scroll.set)
        self.body.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        body_scroll.pack(side=tk.RIGHT, fill=tk.Y)

        attachment_frame = ttk.LabelFrame(self.root, text="Attachments", padding=6)
        attachment_frame.pack(fill=tk.X, padx=8, pady=(0, 8))
        attachment_buttons = ttk.Frame(attachment_frame)
        attachment_buttons.pack(fill=tk.X, padx=(0, 0), pady=(0, 6))
        ttk.Button(
            attachment_buttons,
            text="Open (Enter)",
            command=self._open_attachment,
        ).pack(side=tk.LEFT, padx=(0, 4))
        ttk.Button(
            attachment_buttons,
            text="Save selected… (Ctrl+S)",
            command=self._save_attachment,
        ).pack(side=tk.LEFT, padx=(0, 4))
        ttk.Button(
            attachment_buttons,
            text="Save all… (Ctrl+Shift+S)",
            command=self._save_all_attachments,
        ).pack(side=tk.LEFT, padx=(0, 4))
        ttk.Button(
            attachment_buttons,
            text="Show in folder (Ctrl+E)",
            command=self._show_attachment_folder,
        ).pack(side=tk.LEFT)
        self.attachments = tk.Listbox(attachment_frame, height=4)
        self.attachments.pack(fill=tk.X)
        self.attachments.bind("<Control-s>", lambda _e: self._save_attachment())
        self.attachments.bind("<Control-S>", lambda _e: self._save_all_attachments())
        self.attachments.bind("<Control-e>", lambda _e: self._show_attachment_folder())
        self.attachments.bind("<Control-E>", lambda _e: self._show_attachment_folder())
        self.attachments.bind("<Return>", lambda _e: self._open_attachment())
        self.attachments.bind("<Up>", lambda _e: self._select_prev_attachment())
        self.attachments.bind("<Down>", lambda _e: self._select_next_attachment())

    @staticmethod
    def _part_text(part):
        payload = part.get_payload(decode=True)
        if payload is None:
            content = part.get_content()
            return content if isinstance(content, str) else ""

        charset = part.get_content_charset() or "utf-8"
        try:
            return payload.decode(charset, errors="replace")
        except LookupError:
            return payload.decode("utf-8", errors="replace")

    @staticmethod
    def _html_to_text(source):
        parser = _HTMLTextExtractor()
        parser.feed(source)
        return "".join(parser.parts).strip()

    def _message_body(self, message):
        plain_parts = []
        html_parts = []

        for part in message.walk():
            if part.is_multipart():
                continue
            if part.get_content_disposition() == "attachment" or part.get_filename():
                continue

            content_type = part.get_content_type()
            if content_type == "text/plain":
                plain_parts.append(self._part_text(part))
            elif content_type == "text/html":
                html_parts.append(self._part_text(part))

        if plain_parts:
            return "\n\n".join(text for text in plain_parts if text.strip())
        if html_parts:
            return self._html_to_text("\n".join(html_parts))
        return ""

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

    def open_file(self):
        paths = filedialog.askopenfilenames(
            title="Open email messages",
            filetypes=[("Email messages", "*.eml"), ("All files", "*.*")],
        )
        if not paths:
            return

        self._load_paths(paths, append=False)

    def _load_paths(self, paths, append):
        loaded_messages = []
        errors = []
        known_paths = {
            os.path.normcase(os.path.abspath(path))
            for path, _message in self.messages
        } if append else set()
        for path in paths:
            if Path(path).suffix.lower() != ".eml":
                errors.append(f"{path}: not an EML file")
                continue
            normalized_path = os.path.normcase(os.path.abspath(path))
            if normalized_path in known_paths:
                continue
            try:
                with open(path, "rb") as eml_file:
                    message = BytesParser(policy=policy.default).parse(eml_file)
                loaded_messages.append((path, message))
                known_paths.add(normalized_path)
            except (OSError, ValueError) as error:
                errors.append(f"{path}: {error}")

        if append:
            was_empty = not self.messages
            self.messages.extend(loaded_messages)
            for path, _message in loaded_messages:
                self.message_list.insert(tk.END, f"{Path(path).name} {Path(path).parent}")
            if was_empty and self.messages:
                self.message_list.selection_set(0)
                self.message_list.activate(0)
                self._show_message(*self.messages[0])
        else:
            self.messages = loaded_messages
            self.edited_message_indexes.clear()
            self.message_list.delete(0, tk.END)
            for path, _message in self.messages:
                self.message_list.insert(tk.END, f"{Path(path).name} {Path(path).parent}")

            if self.messages:
                self.message_list.selection_set(0)
                self.message_list.activate(0)
                self._show_message(*self.messages[0])
            else:
                self._clear_message()

        if errors:
            messagebox.showwarning(
                "Some messages could not be opened",
                "\n".join(errors),
                parent=self.root,
            )

    def _close(self):
        self._disable_file_drop()
        self.root.destroy()

    def _enable_file_drop(self):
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
            if message == 0x0233:
                try:
                    self._load_paths(self._paths_from_drop(wparam), append=True)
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
        except OSError as error:
            self._disable_file_drop()
            messagebox.showerror(
                "Drag and drop unavailable",
                str(error),
                parent=self.root,
            )

    @staticmethod
    def _all_widgets(widget):
        yield widget
        for child in widget.winfo_children():
            yield from EmlViewer._all_widgets(child)

    def _paths_from_drop(self, drop_handle):
        count = self._drag_query_file(drop_handle, 0xFFFFFFFF, None, 0)
        paths = []
        for index in range(count):
            length = self._drag_query_file(drop_handle, index, None, 0)
            buffer = ctypes.create_unicode_buffer(length + 1)
            self._drag_query_file(drop_handle, index, buffer, length + 1)
            paths.append(buffer.value)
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

    def _get_selected_message_index(self):
        """Get the index of the currently selected message, or -1 if none selected."""
        selection = self.message_list.curselection()
        return selection[0] if selection else -1

    def _on_message_selected(self, _event=None):
        message_index = self._get_selected_message_index()
        if message_index >= 0:
            self._show_message(*self.messages[message_index])

    def _select_prev_message(self):
        """Select previous message in list."""
        message_index = self._get_selected_message_index()
        if message_index > 0:
            self.message_list.selection_clear(0, tk.END)
            self.message_list.selection_set(message_index - 1)
            self.message_list.activate(message_index - 1)
            self.message_list.see(message_index - 1)
            self._on_message_selected()
        return "break"

    def _select_next_message(self):
        """Select next message in list."""
        message_index = self._get_selected_message_index()
        if message_index >= 0 and message_index < len(self.messages) - 1:
            self.message_list.selection_clear(0, tk.END)
            self.message_list.selection_set(message_index + 1)
            self.message_list.activate(message_index + 1)
            self.message_list.see(message_index + 1)
            self._on_message_selected()
        return "break"

    def _select_prev_attachment(self):
        """Select previous attachment in list."""
        attachment_selection = self.attachments.curselection()
        if attachment_selection:
            index = attachment_selection[0]
            if index > 0:
                self.attachments.selection_clear(0, tk.END)
                self.attachments.selection_set(index - 1)
                self.attachments.activate(index - 1)
                self.attachments.see(index - 1)
        return "break"

    def _select_next_attachment(self):
        """Select next attachment in list."""
        attachment_selection = self.attachments.curselection()
        if attachment_selection:
            index = attachment_selection[0]
            if index < self.attachments.size() - 1:
                self.attachments.selection_clear(0, tk.END)
                self.attachments.selection_set(index + 1)
                self.attachments.activate(index + 1)
                self.attachments.see(index + 1)
        return "break"

    def _find_message(self, direction):
        query = self.search_entry.get().strip().casefold()
        if not query:
            self.search_status.configure(text="Enter search text")
            return "break"
        if not self.messages:
            self.search_status.configure(text="No messages loaded")
            return "break"

        matches = [
            index
            for index, (_path, message) in enumerate(self.messages)
            if self._message_matches(message, query)
        ]
        if not matches:
            self.search_status.configure(text="No matches")
            return "break"

        current_index = self._get_selected_message_index()
        if direction > 0:
            next_matches = [index for index in matches if current_index < 0 or index > current_index]
            match_index = next_matches[0] if next_matches else matches[0]
        else:
            previous_matches = [index for index in matches if current_index < 0 or index < current_index]
            match_index = previous_matches[-1] if previous_matches else matches[-1]

        self.message_list.selection_clear(0, tk.END)
        self.message_list.selection_set(match_index)
        self.message_list.activate(match_index)
        self.message_list.see(match_index)
        self._show_message(*self.messages[match_index])
        self.search_status.configure(
            text=f"Match {matches.index(match_index) + 1} of {len(matches)}"
        )
        return "break"

    def _message_matches(self, message, query):
        searchable_text = "\n".join(
            [f"{name}: {value}" for name, value in message.items()]
            + [self._message_body(message)]
            + [
                part.get_filename()
                for part in message.walk()
                if part.get_filename()
            ]
        )
        return query in searchable_text.casefold()



    def _edit_header_value(self, event):
        if self.headers_table.identify_region(event.x, event.y) != "cell":
            return

        row_id = self.headers_table.identify_row(event.y)
        column_id = self.headers_table.identify_column(event.x)
        if not row_id or column_id != "#2":
            return

        message_index = self._get_selected_message_index()
        if message_index < 0:
            return
        path, message = self.messages[message_index]
        header_index = int(row_id)
        headers = list(message.items())
        if not 0 <= header_index < len(headers):
            return

        field, old_value = headers[header_index]
        field_name = str(field)
        if sum(1 for name, _ in headers if str(name).lower() == field_name.lower()) > 1:
            messagebox.showwarning(
                "Header not editable",
                f"The '{field_name}' header occurs more than once and cannot be edited here.",
                parent=self.root,
            )
            return

        bounds = self.headers_table.bbox(row_id, column_id)
        if not bounds:
            return
        x, y, width, height = bounds
        editor = ttk.Entry(self.headers_table)
        editor.place(x=x, y=y, width=width, height=height)
        editor.insert(0, str(old_value))
        editor.select_range(0, tk.END)
        editor.focus()

        def save_edit(_event=None):
            if not editor.winfo_exists():
                return "break"

            new_value = editor.get()
            editor.destroy()
            if new_value == str(old_value):
                return "break"

            updated_message = deepcopy(message)
            try:
                updated_message.replace_header(field_name, new_value)
            except (TypeError, ValueError) as error:
                messagebox.showerror("Invalid header value", str(error), parent=self.root)
                return "break"

            self.messages[message_index] = (path, updated_message)
            self.edited_message_indexes.add(message_index)
            self._show_message(path, updated_message)
            self.headers_table.selection_set(row_id)
            return "break"

        editor.bind("<Return>", save_edit)
        editor.bind("<FocusOut>", save_edit)
        editor.bind("<Escape>", lambda _event: editor.destroy())

    def save_as(self):
        message_index = self._get_selected_message_index()
        if message_index < 0:
            messagebox.showinfo("No message selected", "Open and select an EML message first.", parent=self.root)
            return

        source_path, message = self.messages[message_index]
        save_path = filedialog.asksaveasfilename(
            title="Save edited email as",
            initialdir=str(Path(source_path).parent),
            initialfile=f"{Path(source_path).stem}_edited.eml",
            defaultextension=".eml",
            filetypes=[("Email messages", "*.eml"), ("All files", "*.*")],
        )
        if not save_path:
            return

        try:
            with open(save_path, "wb") as eml_file:
                eml_file.write(message.as_bytes(policy=policy.default))
        except (OSError, ValueError, TypeError) as error:
            messagebox.showerror("Could not save message", str(error), parent=self.root)
            return

        self.messages[message_index] = (save_path, message)
        self.edited_message_indexes.discard(message_index)
        self.message_list.delete(message_index)
        self.message_list.insert(
            message_index,
            f"{Path(save_path).name} — {Path(save_path).parent}",
        )
        self.message_list.selection_set(message_index)
        self.message_list.activate(message_index)
        self._show_message(save_path, message)

    def save_all_as(self):
        if not self.messages:
            messagebox.showinfo("No messages loaded", "Open an EML collection first.", parent=self.root)
            return

        output_dir = filedialog.askdirectory(
            title="Choose a folder for the numbered EML files",
            mustexist=True,
        )
        if not output_dir:
            return

        digits = max(1, len(str(len(self.messages))))
        destinations = [
            Path(output_dir)
            / f"{index:0{digits}d}_{Path(source_path).stem}_edited.eml"
            for index, (source_path, _message) in enumerate(self.messages, start=1)
        ]
        existing_files = [str(path) for path in destinations if path.exists()]
        if existing_files:
            messagebox.showerror(
                "Files already exist",
                "No files were saved. Choose an empty folder or remove these files:\n"
                + "\n".join(existing_files),
                parent=self.root,
            )
            return

        saved_count = 0
        total = len(self.messages)
        for (source_path, message), destination in zip(self.messages, destinations):
            output_created = False
            try:
                message_bytes = message.as_bytes(policy=policy.default)
                with open(destination, "xb") as eml_file:
                    output_created = True
                    eml_file.write(message_bytes)
            except (OSError, ValueError, TypeError) as error:
                cleanup_error = None
                if output_created:
                    try:
                        os.remove(destination)
                    except OSError as cleanup_exception:
                        cleanup_error = cleanup_exception

                details = (
                    f"Saved {saved_count} of {total} files to:\n{output_dir}\n\n"
                    f"Could not save {destination}:\n{error}"
                )
                if cleanup_error:
                    details += f"\n\nCould not remove the incomplete file:\n{cleanup_error}"
                messagebox.showerror("Batch save incomplete", details, parent=self.root)
                return
            saved_count += 1

        for index, destination in enumerate(destinations):
            _source_path, message = self.messages[index]
            self.messages[index] = (str(destination), message)
        self.edited_message_indexes.clear()

        message_index = self._get_selected_message_index()
        if message_index < 0:
            message_index = 0
        
        self.message_list.delete(0, tk.END)
        for path, _message in self.messages:
            self.message_list.insert(tk.END, f"{Path(path).name} {Path(path).parent}")
        
        if message_index < len(self.messages):
            self.message_list.selection_set(message_index)
            self.message_list.activate(message_index)
            self.message_list.see(message_index)
            self._show_message(*self.messages[message_index])
        elif self.messages:
            self.message_list.selection_set(0)
            self.message_list.activate(0)
            self.message_list.see(0)
            self._show_message(*self.messages[0])
        else:
            self._clear_message()
        
        messagebox.showinfo(
            "Save complete",
            f"Saved {total} EML files in sequence to:\n{output_dir}",
            parent=self.root,
        )

    def _clear_message(self):
        self.path_label.configure(text="No message opened")
        self.root.title("Simple EML Viewer")
        self.headers_table.delete(*self.headers_table.get_children())
        self._loading_body = True
        self.body.configure(state=tk.NORMAL)
        self.body.delete("1.0", tk.END)
        self.body.edit_modified(False)
        self._loading_body = False
        self.attachments.delete(0, tk.END)

    def _show_message(self, path, message):
        message_index = self._get_selected_message_index()
        self._update_message_status(path, message_index)
        self.headers_table.delete(*self.headers_table.get_children())
        for header_index, (name, value) in enumerate(message.items()):
            self.headers_table.insert(
                "",
                tk.END,
                iid=str(header_index),
                values=(str(name), str(value)),
            )

        self._loading_body = True
        self.body.configure(state=tk.NORMAL)
        self.body.delete("1.0", tk.END)
        self.body.insert("1.0", self._message_body(message))
        self.body.edit_modified(False)
        self._loading_body = False

        self.attachments.delete(0, tk.END)
        filenames = [
            part.get_filename()
            for part in message.walk()
            if part.get_filename()
        ]
        if filenames:
            for filename in filenames:
                self.attachments.insert(tk.END, filename)
            self.open_attachments_btn.config(state=tk.NORMAL)
        else:
            self.attachments.insert(tk.END, "(No attachments)")
            self.open_attachments_btn.config(state=tk.DISABLED)

    def _open_attachment(self):
        message_index = self._get_selected_message_index()
        if message_index < 0:
            messagebox.showinfo("No message selected", "Open and select an EML message first.", parent=self.root)
            return

        attachment_selection = self.attachments.curselection()
        if not attachment_selection:
            messagebox.showinfo("No attachment selected", "Select an attachment to open.", parent=self.root)
            return

        attachment_index = attachment_selection[0]
        _source_path, message = self.messages[message_index]

        attachments = [
            part for part in message.walk()
            if part.get_filename()
        ]
        if attachment_index >= len(attachments):
            messagebox.showerror("Error", "Attachment not found.", parent=self.root)
            return

        attachment_part = attachments[attachment_index]
        filename = attachment_part.get_filename()
        payload = attachment_part.get_payload(decode=True)

        import tempfile
        import subprocess

        try:
            with tempfile.NamedTemporaryFile(suffix=Path(filename).suffix, delete=False) as temp_file:
                temp_path = temp_file.name
                temp_file.write(payload)

            if os.name == "nt":
                os.startfile(str(temp_path))
            else:
                subprocess.Popen(["xdg-open", str(temp_path)])
        except (OSError, ValueError, TypeError) as error:
            messagebox.showerror("Could not open attachment", str(error), parent=self.root)

    def _save_attachment(self):
        message_index = self._get_selected_message_index()
        if message_index < 0:
            messagebox.showinfo("No message selected", "Open and select an EML message first.", parent=self.root)
            return

        attachment_selection = self.attachments.curselection()
        if not attachment_selection:
            messagebox.showinfo("No attachment selected", "Select an attachment to save.", parent=self.root)
            return

        attachment_index = attachment_selection[0]
        _source_path, message = self.messages[message_index]

        attachments = [
            part for part in message.walk()
            if part.get_filename()
        ]
        if attachment_index >= len(attachments):
            messagebox.showerror("Error", "Attachment not found.", parent=self.root)
            return

        attachment_part = attachments[attachment_index]
        filename = attachment_part.get_filename()

        save_path = filedialog.asksaveasfilename(
            title="Save attachment as",
            initialfile=filename,
            parent=self.root,
        )
        if not save_path:
            return

        try:
            with open(save_path, "wb") as f:
                f.write(attachment_part.get_payload(decode=True))
            messagebox.showinfo("Success", f"Attachment saved to:\n{save_path}", parent=self.root)
        except (OSError, ValueError, TypeError) as error:
            messagebox.showerror("Could not save attachment", str(error), parent=self.root)

    def _save_all_attachments(self):
        message_index = self._get_selected_message_index()
        if message_index < 0:
            messagebox.showinfo("No message selected", "Open and select an EML message first.", parent=self.root)
            return

        _source_path, message = self.messages[message_index]

        attachments = [
            part for part in message.walk()
            if part.get_filename()
        ]
        if not attachments:
            messagebox.showinfo("No attachments", "This message has no attachments.", parent=self.root)
            return

        output_dir = filedialog.askdirectory(
            title="Choose folder to save all attachments",
            parent=self.root,
        )
        if not output_dir:
            return

        saved_count = 0
        for attachment_part in attachments:
            filename = attachment_part.get_filename()
            save_path = Path(output_dir) / filename

            try:
                with open(save_path, "wb") as f:
                    f.write(attachment_part.get_payload(decode=True))
                saved_count += 1
            except (OSError, ValueError, TypeError) as error:
                messagebox.showerror(
                    "Could not save attachment",
                    f"Failed to save {filename}:\n{error}",
                    parent=self.root,
                )
                return

        messagebox.showinfo(
            "Success",
            f"Saved {saved_count} attachment(s) to:\n{output_dir}",
            parent=self.root,
        )

    def _show_attachment_folder(self):
        message_index = self._get_selected_message_index()
        if message_index < 0:
            messagebox.showinfo("No message selected", "Open and select an EML message first.", parent=self.root)
            return

        attachment_selection = self.attachments.curselection()
        if not attachment_selection:
            messagebox.showinfo("No attachment selected", "Select an attachment.", parent=self.root)
            return

        attachment_index = attachment_selection[0]
        _source_path, message = self.messages[message_index]

        attachments = [
            part for part in message.walk()
            if part.get_filename()
        ]
        if attachment_index >= len(attachments):
            messagebox.showerror("Error", "Attachment not found.", parent=self.root)
            return

        attachment_part = attachments[attachment_index]
        filename = attachment_part.get_filename()

        import tempfile
        import subprocess

        try:
            with tempfile.TemporaryDirectory() as temp_dir:
                temp_path = Path(temp_dir) / filename
                temp_path.write_bytes(attachment_part.get_payload(decode=True))

                if os.name == "nt":
                    subprocess.Popen(["explorer", "/select,", str(temp_path)])
                else:
                    folder = str(temp_path.parent)
                    subprocess.Popen(["xdg-open", folder])
        except (OSError, ValueError, TypeError) as error:
            messagebox.showerror("Could not open folder", str(error), parent=self.root)

    def _view_and_open_attachments(self):
        message_index = self._get_selected_message_index()
        if message_index < 0:
            messagebox.showinfo("No message selected", "Open and select an EML message first.", parent=self.root)
            return

        _source_path, message = self.messages[message_index]

        attachments = [
            part for part in message.walk()
            if part.get_filename()
        ]
        if not attachments:
            messagebox.showinfo("No attachments", "This message has no attachments.", parent=self.root)
            return

        attachment_window = tk.Toplevel(self.root)
        attachment_window.title(f"Attachments - Message {message_index + 1}")
        attachment_window.geometry("500x400")

        frame = ttk.Frame(attachment_window, padding=8)
        frame.pack(fill=tk.BOTH, expand=True)

        ttk.Label(frame, text=f"Found {len(attachments)} attachment(s):", font=("TkDefaultFont", 10, "bold")).pack(anchor=tk.W, pady=(0, 8))

        list_frame = ttk.Frame(frame)
        list_frame.pack(fill=tk.BOTH, expand=True, pady=(0, 8))

        attachment_list = tk.Listbox(list_frame, height=12)
        scrollbar = ttk.Scrollbar(list_frame, orient=tk.VERTICAL, command=attachment_list.yview)
        attachment_list.configure(yscrollcommand=scrollbar.set)

        for part in attachments:
            filename = part.get_filename()
            size = len(part.get_payload(decode=True))
            size_str = self._format_size(size)
            attachment_list.insert(tk.END, f"{filename} ({size_str})")

        attachment_list.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)
        
        attachment_list.bind("<Double-Button-1>", lambda _e: open_selected() if attachment_list.curselection() else None)
        attachment_list.bind("<Return>", lambda _e: open_selected() if attachment_list.curselection() else None)

        button_frame = ttk.Frame(frame)
        button_frame.pack(fill=tk.X, pady=(0, 0))

        def save_selected():
            if not attachment_list.curselection():
                messagebox.showinfo("No selection", "Select an attachment to save.", parent=attachment_window)
                return
            idx = attachment_list.curselection()[0]
            if idx < self.attachments.size():
                self.attachments.selection_clear(0, tk.END)
                self.attachments.selection_set(idx)
                self._save_attachment()

        def open_selected():
            if not attachment_list.curselection():
                messagebox.showinfo("No selection", "Select an attachment to open.", parent=attachment_window)
                return
            idx = attachment_list.curselection()[0]
            if idx < self.attachments.size():
                self.attachments.selection_clear(0, tk.END)
                self.attachments.selection_set(idx)
                self._open_attachment()

        ttk.Button(button_frame, text="Open (↵ or Double-click)", command=open_selected).pack(side=tk.LEFT, padx=(0, 4))
        ttk.Button(button_frame, text="Save (Ctrl+S)", command=save_selected).pack(side=tk.LEFT)

    def _view_attachments_window(self):
        message_index = self._get_selected_message_index()
        if message_index < 0:
            messagebox.showinfo("No message selected", "Open and select an EML message first.", parent=self.root)
            return

        _source_path, message = self.messages[message_index]

        attachments = [
            part for part in message.walk()
            if part.get_filename()
        ]
        if not attachments:
            messagebox.showinfo("No attachments", "This message has no attachments.", parent=self.root)
            return

        attachment_window = tk.Toplevel(self.root)
        attachment_window.title(f"Attachments - Message {message_index + 1}")
        attachment_window.geometry("500x400")

        frame = ttk.Frame(attachment_window, padding=8)
        frame.pack(fill=tk.BOTH, expand=True)

        ttk.Label(frame, text=f"Found {len(attachments)} attachment(s):", font=("TkDefaultFont", 10, "bold")).pack(anchor=tk.W, pady=(0, 8))

        list_frame = ttk.Frame(frame)
        list_frame.pack(fill=tk.BOTH, expand=True, pady=(0, 8))

        attachment_list = tk.Listbox(list_frame, height=12)
        scrollbar = ttk.Scrollbar(list_frame, orient=tk.VERTICAL, command=attachment_list.yview)
        attachment_list.configure(yscrollcommand=scrollbar.set)

        for part in attachments:
            filename = part.get_filename()
            size = len(part.get_payload(decode=True))
            size_str = self._format_size(size)
            attachment_list.insert(tk.END, f"{filename} ({size_str})")

        attachment_list.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)

        button_frame = ttk.Frame(frame)
        button_frame.pack(fill=tk.X, pady=(0, 0))

        def save_selected():
            if not attachment_list.curselection():
                messagebox.showinfo("No selection", "Select an attachment to save.", parent=attachment_window)
                return
            idx = attachment_list.curselection()[0]
            if idx < self.attachments.size():
                self.attachments.selection_clear(0, tk.END)
                self.attachments.selection_set(idx)
                self._save_attachment()

        def open_selected():
            if not attachment_list.curselection():
                messagebox.showinfo("No selection", "Select an attachment to open.", parent=attachment_window)
                return
            idx = attachment_list.curselection()[0]
            if idx < self.attachments.size():
                self.attachments.selection_clear(0, tk.END)
                self.attachments.selection_set(idx)
                self._open_attachment()

        ttk.Button(button_frame, text="Open", command=open_selected).pack(side=tk.LEFT, padx=(0, 4))
        ttk.Button(button_frame, text="Save…", command=save_selected).pack(side=tk.LEFT)

    @staticmethod
    def _format_size(size):
        for unit in ("B", "KB", "MB", "GB"):
            if size < 1024:
                return f"{size:.1f} {unit}"
            size /= 1024
        return f"{size:.1f} TB"

    def _select_attachment_dialog(self):
        message_index = self._get_selected_message_index()
        if message_index < 0:
            messagebox.showinfo("No message selected", "Open and select an EML message first.", parent=self.root)
            return

        _source_path, message = self.messages[message_index]

        attachments = [
            part for part in message.walk()
            if part.get_filename()
        ]
        if not attachments:
            messagebox.showinfo("No attachments", "This message has no attachments.", parent=self.root)
            return

        dialog = tk.Toplevel(self.root)
        dialog.title("Select attachment")
        dialog.geometry("400x300")
        dialog.transient(self.root)
        dialog.grab_set()

        frame = ttk.Frame(dialog, padding=12)
        frame.pack(fill=tk.BOTH, expand=True)

        ttk.Label(frame, text="Select attachment:", font=("TkDefaultFont", 10, "bold")).pack(anchor=tk.W, pady=(0, 8))

        list_frame = ttk.Frame(frame)
        list_frame.pack(fill=tk.BOTH, expand=True, pady=(0, 12))

        attachment_list = tk.Listbox(list_frame, height=10)
        scrollbar = ttk.Scrollbar(list_frame, orient=tk.VERTICAL, command=attachment_list.yview)
        attachment_list.configure(yscrollcommand=scrollbar.set)

        for part in attachments:
            filename = part.get_filename()
            size = len(part.get_payload(decode=True))
            size_str = self._format_size(size)
            attachment_list.insert(tk.END, f"{filename} ({size_str})")

        attachment_list.pack(side=tk.LEFT, fill=tk.BOTH, expand=True)
        scrollbar.pack(side=tk.RIGHT, fill=tk.Y)

        button_frame = ttk.Frame(frame)
        button_frame.pack(fill=tk.X, side=tk.BOTTOM)

        def select_and_close():
            if not attachment_list.curselection():
                messagebox.showinfo("No selection", "Select an attachment.", parent=dialog)
                return
            idx = attachment_list.curselection()[0]
            self.attachments.selection_clear(0, tk.END)
            self.attachments.selection_set(idx)
            self.attachments.activate(idx)
            self.attachments.see(idx)
            dialog.destroy()

        ttk.Button(button_frame, text="Select", command=select_and_close).pack(side=tk.LEFT, padx=(0, 4))
        ttk.Button(button_frame, text="Cancel", command=dialog.destroy).pack(side=tk.LEFT)

        attachment_list.focus_set()
        dialog.wait_window()

    def _update_message_status(self, path, message_index):
        message_number = message_index + 1 if message_index is not None else 1
        collection_size = len(self.messages)
        edited_marker = (
            " [edited]"
            if message_index is not None and message_index in self.edited_message_indexes
            else ""
        )
        self.path_label.configure(
            text=f"Active collection: {collection_size} messages — "
            f"{message_number}/{collection_size}{edited_marker}: {path}"
        )
        self.root.title(
            f"Simple EML Viewer - {Path(path).name} ({message_number}/{collection_size}){edited_marker}"
        )


if __name__ == "__main__":
    root = tk.Tk()
    EmlViewer(root)
    root.mainloop()
