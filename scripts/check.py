#!/usr/bin/env python3
"""Check the build logs and scan the sources.

Usage: python3 scripts/check.py REPO_DIR LOG_DIR

For each receipt (C133Week, WangXuAxioms, C133Week8):
  - the log has one axiom report per `#print axioms` line in the source;
  - every report lists only propext, Classical.choice and Quot.sound.
Over every .lean file in src/, with comments removed first:
  - no sorry, admit, native_decide or sorryAx;
  - no axiom, opaque, unsafe, extern or implemented_by declarations;
  - lists every set_option in use.
Mentions of these words inside comments are counted and printed, not failed.
Writes LOG_DIR/axioms-<receipt>.txt and exits 1 if any check fails.
"""
import glob
import os
import re
import sys
from collections import Counter

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
RECEIPTS = {
    "C133Week": "src/C133Week.lean",
    "WangXuAxioms": "src/WangXuAxioms.lean",
    "C133Week8": "src/C133Week8.lean",
}
# Checked only when its log exists (scripts/check_statements.sh writes it).
OPTIONAL = {"StatementCheck": "src/StatementCheck.lean"}
REPORT = re.compile(r"^'(.*)' depends on axioms: \[(.*)\]\s*$")
NOAX = re.compile(r"^'(.*)' does not depend on any axioms\s*$")


def strip_comments(text):
    """Remove Lean comments (nested /- -/ blocks and -- lines), keeping newlines.
    String literals are copied as they are."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        two = text[i:i + 2]
        if depth == 0 and text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == '\\' else 1
            out.append(text[i:j + 1])
            i = j + 1
        elif two == "/-":
            depth += 1
            i += 2
        elif depth > 0 and two == "-/":
            depth -= 1
            i += 2
        elif depth > 0:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def main(repo, logs):
    ok = True
    todo = dict(RECEIPTS)
    for name, src in OPTIONAL.items():
        if os.path.exists(os.path.join(logs, name + ".log")):
            todo[name] = src
    for name, src in todo.items():
        text = open(os.path.join(repo, src), encoding="utf-8").read()
        want = len(re.findall(r"^#print axioms ", text, re.M))
        log = open(os.path.join(logs, name + ".log"), encoding="utf-8").read()
        lines, bad = [], []
        for line in log.splitlines():
            m = REPORT.match(line)
            if m:
                axs = {a.strip() for a in m.group(2).split(",") if a.strip()}
                lines.append(line)
                if not axs <= ALLOWED:
                    bad.append(line)
            elif NOAX.match(line):
                lines.append(line)
        errors = len(re.findall(r": error", log))
        with open(os.path.join(logs, "axioms-%s.txt" % name), "w", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
        status = "OK" if (len(lines) == want and not bad and errors == 0) else "FAIL"
        if status == "FAIL":
            ok = False
        print("%s: %d #print axioms lines, %d reports, %d outside the standard three, %d errors: %s"
              % (name, want, len(lines), len(bad), errors, status))
        for b in bad:
            print("  NOT CLEAN: " + b)

    files = sorted(glob.glob(os.path.join(repo, "src", "**", "*.lean"), recursive=True))
    nlines = 0
    hits = Counter()
    incomment = Counter()
    opts = Counter()
    forbidden = re.compile(r"\b(sorry|admit|native_decide|sorryAx)\b")
    decl = re.compile(r"^\s*(@\[[^\]]*\]\s*)?((private|protected|noncomputable|partial)\s+)*"
                      r"(axiom|opaque|unsafe)\b|@\[\s*(extern|implemented_by)\b")
    for fn in files:
        raw = open(fn, encoding="utf-8").read()
        code = strip_comments(raw)
        rel = os.path.relpath(fn, repo)
        nlines += raw.count("\n")
        for k, line in enumerate(code.split("\n"), 1):
            for m in forbidden.finditer(line):
                hits["%s:%d %s" % (rel, k, m.group(1))] += 1
            if decl.search(line):
                hits["%s:%d declaration: %s" % (rel, k, line.strip()[:60])] += 1
            m = re.match(r"^\s*set_option\s+(\S+)", line)
            if m:
                opts[m.group(1)] += 1
        for k, line in enumerate(raw.split("\n"), 1):
            if forbidden.search(line) or decl.search(line):
                incomment["%s:%d" % (rel, k)] += 1
    for key in list(incomment):
        if any(h.startswith(key + " ") for h in hits):
            del incomment[key]
    print("scanned %d files, %d lines" % (len(files), nlines))
    for k in sorted(incomment):
        print("  (inside a comment, not code) " + k)
    if hits:
        ok = False
        for k, v in sorted(hits.items()):
            print("  FORBIDDEN %s: %d" % (k, v))
    else:
        print("  sorry/admit/native_decide/sorryAx: 0; axiom/opaque/unsafe/extern/implemented_by declarations: 0")
    print("  set_option in use: " + ", ".join("%s (%d)" % kv for kv in sorted(opts.items())))
    print("RESULT: " + ("PASS" if ok else "FAIL"))
    return 0 if ok else 1


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1], sys.argv[2]))
