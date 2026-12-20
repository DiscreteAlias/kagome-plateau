"""Direct small-integer checks of the spin conventions in Sections 1 and 12.

The 72-site example uses the third row of the trace. This script checks
explicit states and local terms, without diagonalizing the 72-spin system.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def triangle():
    """Compare the two constructions column by column in the 8-state basis."""
    for word in range(8):
        # Work in units of J/2, relative to the all-up state. Split the
        # field equally between the two triangles containing each spin.
        direct = Counter({word: 3 * word.bit_count()})
        factor = Counter()
        for i, j in combinations((1, 2, 4), 2):
            if bool(word & i) != bool(word & j):
                direct[word] -= 1
                direct[word ^ i ^ j] += 1
            if word & i and word & j:
                factor[word] += 2
        # Q raises a down spin. Q dagger then lowers an up spin.
        for i in (1, 2, 4):
            if word & i:
                raised = word ^ i
                for j in (1, 2, 4):
                    if not raised & j:
                        factor[raised | j] += 1
        require(direct == factor, f"triangle column {word:03b}")
    print("All eight columns of the triangle operator agree in units J/2.")


def crystal():
    """Build the quotient by (6,0),(1,4) and test all three crystal colors."""
    def cell(x, y):
        return (x - y // 4) % 6, y % 4

    def edge(p, q):
        return tuple(sorted((p, q)))

    centers = list(product(range(6), range(4)))
    faces = []
    for x, y in centers:
        left, right = cell(x + 1, y), cell(x, y + 1)
        for end in (cell(x, y), cell(x + 1, y + 1)):
            faces.append((edge(left, right), edge(right, end), edge(end, left)))
    counts = Counter(e for face in faces for e in face)
    require(len(faces) == 48 and counts and set(counts.values()) == {2}, "incidences")
    require(len(counts) == 72, "spin count")
    steps = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    for color in range(3):
        # amplitude[e] is its signed single-flip coefficient within a star.
        amplitude, owner = {}, {}
        for x, y in centers:
            if (x - y) % 3 == color:
                for i, (dx, dy) in enumerate(steps):
                    e = edge((x, y), cell(x + dx, y + dy))
                    require(e in counts and e not in owner, "overlapping stars")
                    amplitude[e], owner[e] = (-1)**i, (x, y)
        k = len(set(owner.values()))
        require(k == 8 and Fraction(72 - 2*k, 72) == Fraction(7, 9), "magnetization")
        for face in faces:
            active = [e for e in face if e in owner]
            require(len(active) == 2 and len({owner[e] for e in active}) == 1,
                    "a face can see two independent flips")
            require(sum(amplitude[e] for e in active) == 0, "missing cancellation")
        # A deliberate sign error must spoil precisely two cancellations.
        amplitude[min(amplitude)] *= -1
        nonzero = sum(sum(amplitude.get(e, 0) for e in f) != 0 for f in faces)
        require(nonzero == 2, "wrong number of failed faces after changing one sign")
    print("72 spins, 48 faces, 8 flips. All three crystals cancel at magnetization 7/9.")
    print("Changing one amplitude sign breaks cancellation on exactly two faces.")


def ring():
    """Enumerate moves of the two flips on one ring, grouped by separation."""
    def distance(a, b):
        return min((a-b) % 6, (b-a) % 6)

    rows = {}
    for i, j in combinations(range(6), 2):
        sep = distance(i, j)
        row = [0, 0, 0]
        row[sep-1] = 4 + 2 * (sep == 1)
        for fixed, moving in ((i, j), (j, i)):
            for delta in (-1, 1):
                new = (moving + delta) % 6
                if new != fixed:
                    row[distance(fixed, new)-1] += 1
        require(rows.setdefault(sep, row) == row, "separation classes do not close")
    require(rows == {1: [6, 2, 0], 2: [2, 4, 2], 3: [0, 4, 4]}, "ring entries")
    # This integer quotient is similar to twice the normalized compression.
    # Four evaluations suffice for the degree-three polynomial identity.
    for t in range(4):
        det = (t-6)*((t-4)**2-8) - 4*(t-4)
        require(det == (t-8)*(t*t-6*t+4), "trial polynomial")
    print("15 ring configurations give the upper comparison (3 - sqrt(5))/2.")


if __name__ == "__main__":
    triangle()
    crystal()
    ring()
