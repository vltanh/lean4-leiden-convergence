"""Check the links between the manuscript, Lean library and comparator."""

from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
MODULES = sorted((ROOT / "Leiden").rglob("*.lean"))
PAPER = ROOT / "docs/paper"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def index():
    lines = ["# Lean results", "",
             "The links point to theorem and lemma statements. "
             "See the [result guide](results.md) for their mathematical scope.", "",
             "| Module | Namespace | Theorems and lemmas |", "| --- | --- | --- |"]
    for path in [ROOT / "Palomar/Solution.lean", *MODULES]:
        source = path.read_text()
        (namespace,) = re.findall(r"^namespace (\S+)", source, re.M)
        url = "../" + path.relative_to(ROOT).as_posix()
        links = []
        for line_no, line in enumerate(source.splitlines(), 1):
            match = re.match(r"(?:theorem|lemma) (\S+)", line)
            if match:
                links.append(f"[`{match[1]}`]({url}#L{line_no})")
        lines.append(f"| [{path.stem}]({url}) | `{namespace}` | {', '.join(links)} |")
    return "\n".join(lines) + "\n"


def check_library():
    paths = {p.relative_to(ROOT).with_suffix("").as_posix().replace("/", "."): p
             for p in [ROOT / "Leiden.lean", *MODULES]}
    audit = (ROOT / "scripts/Audit.lean").read_text()
    imports = set(re.findall(r"^import all (\S+)", audit, re.M))
    require(imports == set(paths) | {"Palomar.Solution"}, "Audit imports differ from the library")
    seen, todo = set(), ["Leiden"]
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        todo.extend(re.findall(r"^public import (Leiden\.\S+)", paths[name].read_text(), re.M))
    require(seen == set(paths), f"Unreachable modules: {set(paths) - seen}")
    layout = (ROOT / "docs/layout.md").read_text()
    for p in MODULES:
        require(f"../{p.relative_to(ROOT)})" in layout, f"Missing module link for {p.stem}")


def check_statements():
    comparator = json.loads((ROOT / "Palomar/comparator.json").read_text())
    names = comparator["theorem_names"]
    for side in ["challenge", "solution"]:
        path = ROOT / (comparator[f"{side}_module"].replace(".", "/") + ".lean")
        source = path.read_text()
        (ns,) = re.findall(r"^namespace (\S+)", source, re.M)
        found = re.findall(r"^theorem (\S+)", source, re.M)
        require([ns + "." + x for x in found] == names, f"Comparator mismatch in {path.name}")
        if side == "challenge":
            require(all(x.startswith("Mathlib.") for x in
                        re.findall(r"^(?:public )?import (\S+)", source, re.M)),
                    "The challenge must import only Mathlib")
    metadata = (ROOT / "Palomar/formalization.yaml").read_text()
    require(re.findall(r"^      lean: (\S+)$", metadata, re.M) == names, "Metadata mismatch")
    labels = re.findall(r'^    - source: "([^"]+)"', metadata, re.M)
    tex = "\n".join(p.read_text() for p in PAPER.rglob("*.tex"))
    require(len(labels) == len(names) and all(tex.count(r"\label{" + x + "}") == 1 for x in labels),
            "Missing or ambiguous manuscript label")
    readme = (ROOT / "README.md").read_text()
    for name in names:
        require(f"`{name.split('.')[-1]}`" in readme, f"Missing README entry for {name}")


def check_results():
    results = (ROOT / "docs/results.md").read_text()

    def sections(file):
        source = file.read_text()
        for match in re.finditer(r"\\input\{([^}]+)\}|\\begin\{(lemma|theorem|proposition|corollary)\}"
                                 r"(?:\[[^\]]*\])?\\label\{([^}]+)\}", source):
            if match[1]:
                yield from sections(PAPER / (match[1] + ".tex"))
            else:
                yield match[2].capitalize(), file.name

    for i, (kind, file) in enumerate(sections(PAPER / "main.tex"), 1):
        entry = f"[{kind} {i}](paper/sections/{file})"
        require(entry in results, f"Missing result {entry}")
    for doc in [ROOT / "README.md", *(ROOT / "docs").glob("*.md")]:
        for url in re.findall(r"\]\(([^)\s#]+)(?:#[^)]*)?\)", doc.read_text()):
            if "://" not in url:
                require((doc.parent / url).exists(), f"Broken link in {doc.name}: {url}")


if __name__ == "__main__":
    target = ROOT / "docs/declarations.md"
    if sys.argv[1:] == ["--index"]:
        print(index(), end="")
    else:
        check_library()
        check_statements()
        check_results()
        require(target.read_text() == index(), "Regenerate the index with scripts/check_sync.py --index")
        print("Library, declarations, manuscript, metadata and comparator agree.")
