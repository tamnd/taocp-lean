#!/usr/bin/env python3
"""Check F4 of spec 06.6 on the problem files.

An answer of kind K3 must be a closed form. It must not repeat the sum or the product of the exercise, and it must not refer to the statement. This script reads the body of each `def answer` in the K3 and K4 files of TAOCP/Problems and fails if the body has one of the forbidden tokens. A person still reads each answer: the script only finds the plain leaks.

Some closed forms need a sum or a product that is not the quantity itself: a finite sum of fixed length, a product over the parts of a partition, or the generating function that the exercise gives. Such a file goes in manifests/f4-allow.txt with a reason, and a reviewer reads each line of that list.
"""
import pathlib
import re
import sys

FORBIDDEN = ["∑", "∏", "Finset.", "finsum", "finprod", "List.", ".sum", ".prod", "statement", "Classical.choose", "sorry"]
START = re.compile(r"^(noncomputable\s+)?def\s+answer\b")
END = re.compile(r"^(theorem|lemma|def|noncomputable|abbrev|structure|inductive|instance|namespace|end|/--|@\[)\b")


def bodies(text):
    lines = text.splitlines()
    i = 0
    while i < len(lines):
        if START.match(lines[i].strip()) and not lines[i].startswith(" "):
            body = [lines[i]]
            j = i + 1
            while j < len(lines) and lines[j].strip() and not END.match(lines[j]):
                body.append(lines[j])
                j += 1
            yield i + 1, "\n".join(body)
            i = j
        else:
            i += 1


KIND = re.compile(r"^Kind: (K[0-9])", re.M)


def allowed():
    allow = {}
    path = pathlib.Path("manifests/f4-allow.txt")
    if path.exists():
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.strip() and not line.startswith("#"):
                name, _, reason = line.partition(" ")
                if not reason.strip():
                    print(f"manifests/f4-allow.txt: {name} has no reason")
                    sys.exit(1)
                allow[name] = reason.strip()
    return allow


def main():
    bad = 0
    count = 0
    allow = allowed()
    for path in sorted(pathlib.Path("TAOCP/Problems").rglob("*.lean")):
        text = path.read_text(encoding="utf-8")
        kind = KIND.search(text)
        if kind and kind.group(1) not in ("K3", "K4"):
            continue
        if str(path) in allow:
            continue
        for line, body in bodies(text):
            count += 1
            code = re.sub(r"--.*", "", body)
            for token in FORBIDDEN:
                if token in code:
                    print(f"{path}:{line}: the answer has `{token}`; write a closed form (spec 06.6, F4)")
                    bad += 1
    print(f"f4: {count} answers read, {bad} problems")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
