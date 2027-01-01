#!/usr/bin/env python3
"""Minimal read-only HTTP server for the DawnGlass — LIVE STATUS dashboard.

Serves `/board`, `/api/board`, `/api/board/logs` using `board_view.py`.
Bind to localhost by default; adapt paths with DAWNGLASS_* environment variables
documented in the repository README. No credentials are read or written by this server.
"""
from __future__ import annotations

import json
import logging
import os
import sys
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import parse_qs, urlsplit

try:
    from .board_view import PAGE as PAGE_BOARD, board_logs, board_payload
except ImportError:  # running as `python3 dashboard/app.py`
    from board_view import PAGE as PAGE_BOARD, board_logs, board_payload

HOST = os.environ.get("DAWNGLASS_DASHBOARD_HOST", "127.0.0.1")
PORT = int(os.environ.get("DAWNGLASS_DASHBOARD_PORT", "8899"))
LOG = logging.getLogger("dawnglass-dashboard")


class Handler(BaseHTTPRequestHandler):
    server_version = "DawnGlassBoard/1.0"

    def log_message(self, format, *args):  # quieter default logs
        LOG.info("%s - %s", self.address_string(), format % args)

    def _send(self, status: int, body: bytes, content_type: str, cache: str = "no-store"):
        self.send_response(status)
        self.send_header("content-type", content_type)
        self.send_header("cache-control", cache)
        self.send_header("x-content-type-options", "nosniff")
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def _send_json(self, status: int, data):
        body = json.dumps(data, ensure_ascii=False).encode("utf-8")
        self._send(status, body, "application/json; charset=utf-8")

    def do_HEAD(self):
        self.do_GET()

    def do_POST(self):
        self._send_json(405, {"error": "read_only_dashboard"})

    def do_GET(self):
        path = urlsplit(self.path).path
        if path in ("/", "/board", "/board/"):
            self._send(200, PAGE_BOARD.encode("utf-8"), "text/html; charset=utf-8")
            return
        if path.startswith("/api/board/logs"):
            qs = parse_qs(urlsplit(self.path).query)

            def _int(name: str, default: int) -> int:
                try:
                    return int((qs.get(name) or [str(default)])[0])
                except ValueError:
                    return default

            try:
                payload = board_logs(
                    offset=_int("offset", 0),
                    limit=_int("limit", 200),
                    level=(qs.get("level") or [""])[0],
                    event=(qs.get("event") or [""])[0],
                    q=(qs.get("q") or [""])[0],
                    order=(qs.get("order") or ["desc"])[0],
                    since_seq=_int("since_seq", 0),
                )
                self._send_json(200, payload)
            except Exception as exc:  # noqa: BLE001
                LOG.exception("board_logs failed")
                self._send_json(500, {"error": str(exc)[:200]})
            return
        if path.startswith("/api/board"):
            try:
                self._send_json(200, board_payload())
            except Exception as exc:  # noqa: BLE001
                LOG.exception("board_payload failed")
                self._send_json(500, {"error": str(exc)[:200]})
            return
        if path in ("/healthz", "/api/health"):
            self._send_json(200, {"ok": True})
            return
        self._send_json(404, {"error": "not_found"})


def main(argv=None) -> int:
    logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
    host = os.environ.get("DAWNGLASS_DASHBOARD_HOST", HOST)
    port = int(os.environ.get("DAWNGLASS_DASHBOARD_PORT", str(PORT)))
    httpd = ThreadingHTTPServer((host, port), Handler)
    LOG.info("DawnGlass LIVE STATUS dashboard: http://%s:%d/board", host, port)
    try:
        httpd.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        httpd.server_close()
    return 0


if __name__ == "__main__":
    sys.exit(main())
