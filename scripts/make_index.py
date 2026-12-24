#!/usr/bin/env python3
"""Build THEOREMS.md from the entry files. Standard library only.

Inputs: entries/*, scripts/palomar_ids.json (a saved copy of the Palomar registry ids and the
commit the entries were read at) and scripts/index_notes.txt (hand-written statement and
hypothesis lines). The output depends only on these files, so a rerun gives the same file.

Run from anywhere: python3 scripts/make_index.py        writes THEOREMS.md
                   python3 scripts/make_index.py --check  exits 1 if THEOREMS.md is stale
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
URL = "https://github.com/sthubbar/goldbach-lean"
YEAR = "2026"


def die(msg):
    sys.exit("make_index: " + msg)


def read(path):
    return path.read_text(encoding="utf-8")


def strip_comments(text):
    """Remove Lean comments, keeping line breaks."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                i += 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


DECL = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|protected|private|noncomputable|nonrec)\s+)*"
    r"(?:theorem|lemma)\s+([^\s({\[:]+)")
SCOPE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:public|noncomputable|meta)\s+)*(namespace|section|end)\b\s*(\S*)")


def declarations(text):
    """Full names of the theorems and lemmas declared in a Lean file."""
    stack, found = [], []
    for line in strip_comments(text).split("\n"):
        m = SCOPE.match(line)
        if m:
            kind, name = m.groups()
            if kind == "namespace":
                stack.extend(("namespace", part) for part in name.split("."))
            elif kind == "section":
                stack.extend(("section", part) for part in (name.split(".") if name else [""]))
            else:
                for _ in (name.split(".") if name else [""]):
                    if stack:
                        stack.pop()
            continue
        m = DECL.match(line)
        if m:
            name = m.group(1)
            if name.startswith("_root_."):
                found.append(name[len("_root_."):])
            else:
                found.append(".".join([p for k, p in stack if k == "namespace"] + [name]))
    return found


IMPORT = re.compile(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", re.M)


def closure(entry, start):
    """Modules of this entry reachable by import from the module `start`."""
    seen, todo = {}, [start]
    while todo:
        module = todo.pop()
        path = entry / (module.replace(".", "/") + ".lean")
        if module in seen or not path.is_file():
            continue
        seen[module] = path
        todo.extend(IMPORT.findall(strip_comments(read(path))))
    return seen


def scalar(value):
    value = value.strip()
    if len(value) > 1 and value[0] == value[-1] and value[0] in "\"'":
        value = value[1:-1].replace('\\"', '"')
    return value


def yaml_title_and_sources(text):
    """project.name and the sources list of a formalization.yaml."""
    title = scalar(re.search(r"^project:\n(?:[ \t]+.*\n)*?  name:(.*)$", text, re.M).group(1))
    block = re.search(r"^sources:\n((?:(?:[ \t].*)?\n)+)", text, re.M)
    sources = []
    for item in re.split(r"^  - ", block.group(1) if block else "", flags=re.M)[1:]:
        item = "    " + item
        source = {}
        for key in ("title", "id", "relationship"):
            m = re.search(r"^    %s:(.*)$" % key, item, re.M)
            source[key] = scalar(m.group(1)) if m else ""
        m = re.search(r"^    authors:\n((?:      - .*\n)+)", item, re.M)
        source["authors"] = [scalar(a[8:]) for a in m.group(1).splitlines()] if m else []
        sources.append(source)
    return title, sources


def cited_papers(sources):
    chosen = [s for s in sources if s["relationship"] in ("formalizes", "adapts")]
    lines = []
    for s in chosen or sources[:1]:
        parts = [", ".join(s["authors"]), '"%s"' % s["title"]]
        if s["id"] and s["id"].lower() != "n/a":
            parts.append(s["id"])
        lines.append(", ".join(p for p in parts if p))
    return lines


def credits(entry):
    """Ported code in this entry, worded after NOTICE, detected from the files present."""
    lab = entry / "LeanLab"
    pnt = ("[PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), "
           "commit `c39a751132c88b6e8080b74c74023fd95b3d8be0`, Apache-2.0")
    out = []
    if (lab / "PNTPort/StrongPNT").is_dir():
        out.append("`LeanLab/PNTPort/StrongPNT/`, except any lab-written `Bridge.lean`, is ported from "
                   + pnt + ", by the PrimeNumberTheoremAnd contributors.")
    sieve = lab / "PNTSieve"
    if sieve.is_dir() and any("Arend Mellendijk" in read(f) for f in sieve.rglob("*.lean")):
        out.append("The Selberg sieve files in `LeanLab/PNTSieve/`, by Arend Mellendijk, are ported from "
                   + pnt + ".")
    if (lab / "PNTPort/PsiChi/SmoothedDirichlet.lean").is_file():
        out.append("`LeanLab/PNTPort/PsiChi/SmoothedDirichlet.lean` is adapted from "
                   "`StrongPNT/MediumPNT.lean` of " + pnt + ".")
    perron = [n for n in ("Sinc", "Cauchy") if (lab / ("PNTPort/Perron/%s.lean" % n)).is_file()]
    if perron:
        out.append("%s in `LeanLab/PNTPort/Perron/`: narrow ports from %s."
                   % (" and ".join("`%s.lean`" % n for n in perron), pnt))
    if (lab / "Linnik/HilbertCosecant.lean").is_file():
        out.append("`LeanLab/Linnik/HilbertCosecant.lean` adapts code from "
                   "[anthropics/zeta-23-lean](https://github.com/anthropics/zeta-23-lean), "
                   "Copyright 2026 Anthropic, PBC, Apache-2.0.")
    if (lab / "BakerHarmanPintz1997/PortedVanDerCorput.lean").is_file():
        out.append("`PortedVanDerCorput.lean` is ported from a Prove2Me submission, Copyright 2026 "
                   "Jason Hickey, Apache-2.0; its differencing part is by Shuze Chen, from openai/math.")
    if (lab / "Ported/Zeta23").is_dir():
        out.append("`ReZeroCount.lean` and two sections of `Routes/Decomp1551b.lean` port code from "
                   "[anthropics/formal-math](https://github.com/anthropics/formal-math), "
                   "Copyright 2026 Anthropic, PBC, Apache-2.0.")
    if (lab / "Routes/Decomp1551a.lean").is_file():
        out.append("One lemma in `LeanLab/Routes/Decomp1551a.lean` adapts Mathlib code, "
                   "Copyright 2026 Terence Tao, Apache-2.0.")
    if (lab / "Vendor/GoldbachRH").is_dir():
        out.append("`LeanLab/Vendor/GoldbachRH/` is vendored from "
                   "[anser-software/goldbach-numbers-in-short-intervals]"
                   "(https://github.com/anser-software/goldbach-numbers-in-short-intervals), "
                   "Copyright 2026 Anton Vynohradov, MIT licence, with parts by Avinash Bhojanapalli "
                   "and He Li; keep `THIRD_PARTY/GoldbachRH-LICENSE`.")
    return out


def load_notes():
    notes, entry = {}, None
    for number, line in enumerate(read(ROOT / "scripts/index_notes.txt").splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        if line.startswith("@"):
            entry = line[1:].strip()
            notes[entry] = {"warn": [], "thm": {}}
        elif line.startswith("! "):
            notes[entry]["warn"].append(line[2:].strip())
        else:
            parts = [p.strip() for p in line.split(" :: ")]
            if len(parts) != 3 or parts[0] in notes[entry]["thm"]:
                die("index_notes.txt line %d is malformed or repeated" % number)
            notes[entry]["thm"][parts[0]] = (parts[1], parts[2])
    return notes


def build():
    saved = json.loads(read(ROOT / "scripts/palomar_ids.json"))
    commit = saved["index_commit"]
    ids = {r["project_path"]: r["id"] for r in saved["registrations"]}
    notes = load_notes()
    entries = sorted(p for p in (ROOT / "entries").iterdir() if p.is_dir())
    names = {e.name for e in entries}
    if names != set(notes):
        die("entries and notes differ: %s" % sorted(names ^ set(notes)))

    readme = read(ROOT / "README.md")
    start = readme.index("The proof in `entries/fltregular` is not")
    ai_words = " ".join(readme[start:readme.index("## Entries")].split())

    blocks, rows, total = [], [], 0
    for entry in entries:
        name = entry.name
        sub = "entries/" + name
        comparator = json.loads(read(next(entry.glob("comparator-*.json"))))
        title, sources = yaml_title_and_sources(read(entry / "formalization.yaml"))
        package = re.search(r'^name\s*=\s*"([^"]+)"', read(entry / "lakefile.toml"), re.M).group(1)
        lean = read(entry / "lean-toolchain").strip().split(":")[-1]
        solution = comparator["solution_module"]
        challenge = read(entry / (comparator["challenge_module"] + ".lean"))
        note = notes[name]
        modules = closure(entry, solution)
        where = {}
        for module in sorted(modules):
            for full in declarations(read(modules[module])):
                where.setdefault(full, []).append(module)

        short = [t.split(".")[-1] for t in comparator["theorem_names"]]
        if sorted(short) != sorted(note["thm"]):
            die("%s: theorem lines differ from the comparator config: %s"
                % (name, sorted(set(short) ^ set(note["thm"]))))

        pid = ids.get(sub, "not registered")
        rows.append("| [%s](#%s) | %s | %d |" % (name, name, pid, len(short)))
        total += len(short)
        b = ["## %s" % name, "", "**%s**" % title, ""]
        for warning in note["warn"]:
            b += ["**Note.** " + warning, ""]
        b += ["- Palomar: %s" % pid,
              "- Package: `%s`, `subDir = \"%s\"`" % (package, sub),
              "- Lean and Mathlib: %s" % lean if name != "fltregular" else
              "- Lean: %s, with the upstream Mathlib revision" % lean,
              "- Import: `public import %s`" % solution,
              "", "Compared theorems:", ""]
        for full, key in zip(comparator["theorem_names"], short):
            statement, hyps = note["thm"][key]
            found = where.get(full)
            if not found:
                die("%s: %s is not declared in any module that %s imports" % (name, full, solution))
            for span in re.findall(r"`([^`]+)`", hyps):
                word = re.split(r"[\s(]", span)[0]
                if re.match(r"[A-Za-z]\w+$", word) and word not in challenge:
                    die("%s: hypothesis %s of %s is not in the Challenge file" % (name, word, key))
            for text in (statement, hyps):
                if re.search("[()\u2013\u2014]", re.sub(r"`[^`]*`", "", text)):
                    die("%s: parenthesis or dash in the prose of %s" % (name, key))
            b.append("- `%s`, in `%s`" % (full, ", ".join(found)))
            b.append("  - %s" % statement)
            b.append("  - Hypotheses: %s" % ("none beyond ranges" if hyps == "-" else hyps))
        b.append("")

        ported = credits(entry)
        if name == "fltregular":
            upstream = sources[0]
            b += ["**Others' work, unchanged.** `FltRegular.lean` and `FltRegular/` are copied from "
                  "[flt-regular](https://github.com/leanprover-community/flt-regular), commit "
                  "`9f051cbeef5201c29c04e33b6061585c5521d2aa`, Apache-2.0, by Alex J. Best, "
                  "Christopher Birkbeck, Riccardo Brasca, Eric Rodriguez Boidi, Ruben Van de Velde, "
                  "Andrew Yang and the other contributors. Cite their work, not ours:", "",
                  "```text",
                  '%s, "%s", Annals of Formalized Mathematics 1, 2025, 103-132, %s'
                  % (", ".join(upstream["authors"]), upstream["title"], upstream["id"]),
                  "https://github.com/leanprover-community/flt-regular",
                  "```", ""]
        else:
            if ported:
                b += ["Ported code, credited as in NOTICE:", ""] + ["- " + p for p in ported] + [""]
            b += ["Cite:", "", "```text",
                  "S. Hubbard, goldbach-lean, %s, commit %s, %s, %s, %s."
                  % (sub, commit, "Palomar " + pid if sub in ids else "not registered with Palomar",
                     URL, YEAR), "```", "", "And the paper formalized:", ""]
            b += ["- " + p for p in cited_papers(sources)] + [""]
        blocks.append("\n".join(b))

    head = [
        "# Theorems in goldbach-lean", "",
        "**The binary Goldbach conjecture is open. Nothing in this repository proves it.** "
        "Results marked Conditional rest on hypotheses that are not proved here.", "",
        "This index covers %d entries and %d compared theorems, read at commit `%s`. "
        "It is built by `scripts/make_index.py`. The plain statements are short summaries; "
        "the `Challenge*.lean` file of each entry is the exact statement." % (len(entries), total, commit),
        "",
        "## How to use an entry", "",
        "Each entry is its own Lake project. Require one by its package name and `subDir`, then import "
        "its solution module. The `Challenge*` modules contain `sorry` and are not for import. "
        "Several entries share module names under `LeanLab`, with differing contents, so do not require "
        "two entries in one project. Tested examples are in [examples](examples/README.md).", "",
        "## How to cite", "",
        "```text",
        "S. Hubbard, goldbach-lean, entries/NAME, commit %s, Palomar ID, %s, %s." % (commit, URL, YEAR),
        "```", "",
        "Please also cite the paper formalized, and keep `LICENSE` and `NOTICE` with any code you reuse. "
        "For `entries/fltregular` cite the flt-regular authors instead. "
        "A Palomar record pins its own commit, which can be older than the one above. "
        "Machine readable form: [CITATION.cff](CITATION.cff).", "",
        "## Who wrote the code", "",
        "From the [README](README.md):", "",
        "> " + ai_words, "",
        "## Entries", "",
        "| Entry | Palomar id | Compared theorems |", "|---|---|---|",
    ]
    text = "\n".join(head + rows + [""] + blocks).rstrip("\n") + "\n"
    # House style: ASCII hyphen for the dash inside quoted titles.
    return text.replace("\u2013", "-").replace("\u2014", "-")


def main():
    text = build()
    target = ROOT / "THEOREMS.md"
    if "--check" in sys.argv[1:]:
        if not target.is_file() or read(target) != text:
            die("THEOREMS.md is stale")
        print("THEOREMS.md is up to date")
        return
    target.write_text(text, encoding="utf-8", newline="\n")
    print("wrote THEOREMS.md, %d bytes" % len(text.encode()))


if __name__ == "__main__":
    main()
