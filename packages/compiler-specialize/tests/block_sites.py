"""Project the direct sites in compiler-emitted LLVM into basic-block rows."""
import hashlib
import re

from build_inputs import BENCH  # registers the compiler benchmark modules
from bootstrap_sites import ALLOC, FUNCTION

LABEL = re.compile(r"^([a-zA-Z0-9_.$-]+):$")


def project(source, output, layout):
    header, width, policy = layout
    if header < 0 or width <= 0 or policy not in ("fresh", "reuse"):
        raise ValueError("invalid allocation layout")
    owner = label = None
    charges = []
    maximum = total = sites = count = functions = 0
    largest = None
    ir = hashlib.sha256()
    feed = hashlib.sha256()

    def flush():
        nonlocal maximum, total, count, largest
        if not charges:
            return
        # Independent reference adds each site separately. The guest
        # receives only the four sufficient statistics, never this answer.
        amount = sum((n + header) * width for reuse, n in charges
                     if not reuse or policy == "fresh")
        if amount > maximum:
            maximum, largest = amount, [owner, label]
        total += len(charges)
        count += 1
        row = [0, 0, 0, 0]
        for reuse, n in charges:
            row[2 * reuse] += 1
            row[2 * reuse + 1] += n
        data = (("\n" if count > 1 else "") + " ".join(map(str, row))).encode()
        output.write(data)
        feed.update(data)
        charges.clear()

    with source.open("rb") as stream:
        for line in stream:
            ir.update(line)
            if line.startswith(b"define "):
                if owner or not (m := FUNCTION.match(line.decode())):
                    raise ValueError("invalid function")
                owner, label = m[1], "entry"
                functions += 1
            elif line.startswith(b"}"):
                flush()
                owner = None
            elif owner and line.rstrip().endswith(b":"):
                flush()
                if not (m := LABEL.fullmatch(line.decode().strip())):
                    raise ValueError("unrecognized label")
                label = m[1]
            elif owner and b"call ptr @prism_" in line and b"alloc" in line:
                m = ALLOC.search(line.decode())
                if not owner or not m or (m[1] == "reuse_alloc") != (m[2] is not None):
                    raise ValueError(f"unsupported allocator: {line[:160]}")
                charges.append((m[1] == "reuse_alloc", int(m[3])))
                sites += 1
    if owner or total != sites or not functions:
        raise ValueError("incomplete LLVM")
    return dict(ir=ir.hexdigest(), rows=feed.hexdigest(), peak=maximum, owner=largest,
                sites=sites, allocating_blocks=count)
