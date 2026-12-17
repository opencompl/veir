"""Check the fuzzer's DAG guarantee and coverage of feasible switch edges."""

from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "Tools"))
from switch_fuzz import DENSITIES, INVERTIBLE, LOSSY, MASK64, TARGETING, apply_op, generate


def domain(block) -> list[int] | None:
    """Every x the truncated load may hold, or None when too many to list."""
    if block.ops and block.ops[0].name == "restrict":
        low, length = block.ops[0].a, block.ops[0].b
        if length > 1 << 12:
            return None
        return [(low + i) % (1 << block.width) for i in range(length)]
    return list(range(1 << block.width)) if block.width <= 12 else None


def check_selector(block, rng: random.Random) -> None:
    """Compare the solver side (contains, nth, preimage) with apply_op."""
    mask = (1 << block.width) - 1
    xs = domain(block)
    if xs is not None:
        image = set()
        for x in xs:
            value = x
            for op in block.ops:
                value = apply_op(op, value, block.width)
            image.add(value)
        assert block.image_size() == len(image), block.ops
        assert {block.nth(i) for i in range(len(image))} == image, block.ops
        if block.width <= 12:
            assert all(block.contains(y) == (y in image) for y in range(mask + 1)), block.ops
        for y in image:
            x = block.preimage(y, rng)
            assert x in set(xs) and block.select(x) == y, (block.ops, y, x)
        return
    for _ in range(20):
        y = block.nth(rng.randrange(block.image_size()))
        assert block.contains(y) and block.select(block.preimage(y, rng)) == y, (block.ops, y)


features: set[str] = set()
widths: set[int] = set()
for seed in range(200):
    program = generate(seed, 24, 64, None, "mixed")
    assert sorted(program.layout) == list(range(len(program.blocks)))
    assert program.layout[0] == 0
    reachable = {0}
    expected = set()
    targets: dict[int, set[str]] = {}
    for index, block in enumerate(program.blocks):
        features.add(block.kind)
        if block.kind == "switch":
            widths.add(block.width)
            features.add(block.density)
            features.add(block.targeting)
            features.update(op.name for op in block.ops)
            features.add(f"{block.fact} fact" if block.fact else "no fact")
            if block.default_unreachable:
                features.add("unreachable default")
                assert block.exhaustive()
            if any(not block.contains(value) for value, _ in block.cases):
                features.add("dead case")
            check_selector(block, random.Random(seed))
        if block.tag_width:
            features.add("tag")
            assert set(block.tags) == {source for source, other in enumerate(program.blocks)
                                       if index in other.successors()}
        if block.uses:
            features.add("selector use")
        if block.weights:
            features.add("branch weights")
            assert len(block.weights) == len(block.cases) + 1
        assert 1 <= block.width <= 64
        values = [value for value, _ in block.cases]
        assert len(values) == len(set(values))
        assert all(0 <= value < 1 << block.width for value in values)
        for target in block.successors():
            assert index < target < len(program.blocks)
            targets.setdefault(target, set()).add(block.kind)
        if len(block.successors()) > len(set(block.successors())):
            features.add("repeated edge")
        if index not in reachable or block.kind == "return":
            continue
        # Compute feasible edges without using Block.probes()/edge(), from
        # the selector's possible values, which check_selector() validates.
        if not block.default_unreachable and len(block.live_cases()) < block.image_size():
            expected.add((index, 0))
            reachable.add(block.default)
        for edge, (value, target) in enumerate(block.cases, 1):
            if block.contains(value):
                expected.add((index, edge))
                reachable.add(target)
    features.update(program.attributes)
    if any("switch" in kinds and "goto" in kinds for kinds in targets.values()):
        features.add("goto into switch target")
    observed = set()
    for inputs, initial, expected_result in program.tests(4):
        # Every input must satisfy its block's facts, or the test is UB.
        for index, block in enumerate(program.blocks):
            if block.fact:
                low, length = block.ops[0].a, block.ops[0].b
                assert (inputs[index] - low) % (1 << block.width) < length
            if block.fact == "range":
                assert (inputs[index] - block.range_base) & MASK64 < length
        result, edges = program.evaluate(inputs, initial)
        assert result == expected_result
        observed.update(edges)
    assert observed == expected, (seed, expected - observed, observed - expected)

assert features >= {"switch", "branch", "goto", "forward", "return", "repeated edge",
                    "goto into switch target", "tag", "selector use", "branch weights",
                    "optsize", "minsize", '"no-jump-tables"="true"', *DENSITIES, *TARGETING,
                    *INVERTIBLE, *LOSSY, "restrict", "range fact", "assume fact",
                    "unreachable default", "dead case"}, set(INVERTIBLE + LOSSY) - features
assert widths >= {1, 3, 31, 32, 63, 64}
# Narrow widths let check_selector() enumerate every step exhaustively.
for seed in range(300):
    program = generate(seed, 24, 64, (1, 2, 3, 4, 5, 7, 8, 9, 12), "mixed")
    for block in program.blocks:
        if block.kind == "switch":
            check_selector(block, random.Random(seed))
# Boundary configurations must also terminate and retain unique cases.
for width in (1, 3, 64):
    for density in DENSITIES:
        for limit in (0, 1, 64):
            program = generate(123, 3, limit, (width,), density)
            for block in program.blocks:
                assert len(block.cases) <= min(limit, 1 << block.width)
                assert len({case for case, _ in block.cases}) == len(block.cases)
            assert program.tests(0)
# With --max-cases 0 no block has a case, so branches must become gotos.
for seed in range(50):
    program = generate(seed, 24, 0, None, "mixed")
    assert all(block.kind != "branch" and not block.cases for block in program.blocks), seed
print("switch fuzzer invariants and edge coverage passed")
