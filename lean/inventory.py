"""Compare the shipped Lean sources, logs and paper map. No Lean execution."""
from collections import Counter
from pathlib import Path
import csv
import hashlib
import re
import tomllib

root = Path(__file__).resolve().parent

def require(condition, message):
    if not condition:
        raise ValueError(message)

def read(path):
    return path.read_text(encoding="utf-8")

groups = {
    'arithmetic133': 1, 'endpoints133': 1, 'formal133': 8, 'formal134': 9, 'dots134': 4, 'formal135': 4, 'bank135': 1, 'formal136': 4,
    ".": 248, "arithmetic128": 1, "arithmetic129": 1, "arithmetic131": 1,
    "arithmetic132": 1, "endpoints131": 2, "endpoints132": 1, "formal130": 4,
    "observations129": 1, "projection132": 4,
}
sources = {}
for group, expected in groups.items():
    paths = sorted((root / group).glob("*.lean"))
    require(len(paths) == expected, group)
    for path in paths:
        require(path.name not in sources, path)
        sources[path.name] = path
regular = {p.stem for p in sources.values() if p.parent == root}
lake = tomllib.loads(read(root / "lakefile.toml"))
require(set(lake["lean_lib"][0]["roots"]) == regular, "Lake targets")
ordered = read(root / "check.py").split('modules = "')[1].split('"')[0].split()
require(Counter(ordered) == Counter(regular), "check.py targets")
replays = re.findall(r"^PASS replay (\w+)$", read(root / "Replay129.log"), re.M)
require(Counter(replays) == Counter(regular), "Replay129 targets")

all_reports = {}
for group in groups:
    log = read(root / group / "Checks.log")
    split = re.split(r"^(?:PASS )?(\w+\.lean) ([0-9a-f]{64})$", log, flags=re.M)
    for i in range(1, len(split), 3):
        name, digest, part = split[i:i+3]
        path = sources[name]
        require(hashlib.sha256(path.read_bytes()).hexdigest() == digest, path)
        reported = {}
        for line in part.splitlines():
            if not line.startswith("'"):
                continue
            match = re.fullmatch(
                r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                line)
            require(match, line)
            declaration, axioms = match.groups()
            used = {a.strip() for a in (axioms or "").split(",") if a.strip()}
            require(used <= {"Classical.choice", "propext", "Quot.sound"}, line)
            require(declaration not in reported, line)
            reported[declaration] = used
        requests = re.findall(r"^#print axioms (\S+)", read(path), re.M)
        require(len(requests) == len(reported) > 0, path)
        for request in requests:
            require(sum(n == request or n.endswith("." + request) for n in reported) == 1,
                    (path, request))
        # Dependency modules appear in more than one transcript.
        require(all_reports.setdefault(name, reported) == reported, name)
require(sources.keys() == all_reports.keys(), "missing transcript")
require(len({n for report in all_reports.values() for n in report}) == 2154,
        "unexpected declaration count")

with (root / "StatementMap.csv").open(encoding="utf-8", newline="") as f:
    rows = list(csv.DictReader(f))
require([int(r["theorem"]) for r in rows] == list(range(1, 388)), "theorem order")
require(Counter(r["evidence"] for r in rows) ==
        {"complete": 32, "component": 254, "related": 101}, "scope totals")
for row in rows:
    name = row["checked_declaration"]
    path = root.parent / row["lean_source"]
    require(path == sources[path.name] and name in all_reports[path.name], name)
    line = read(path).splitlines()[int(row["lean_line"]) - 1]
    require(name.split(".")[-1] in line, (line, name))
    tex = root.parent / row["tex_source"]
    label = "\\label{" + row["label"] + "}"
    require(tex.parent == root.parent / "paper" and label in read(tex), (tex.name, label))
print("PASS 296 Lean source digests, 2154 declaration reports, 248 replay targets")
print("PASS 387 map rows with paper labels and declaration locations")
