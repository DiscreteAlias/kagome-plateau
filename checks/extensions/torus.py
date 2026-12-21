"""Regenerate the two finite ledgers, cross-check the neutral one and check small ranks."""
from pathlib import Path
from tempfile import TemporaryDirectory

import walks
import charts
import chords


def main():
    records = Path(__file__).with_name("records")
    with TemporaryDirectory() as folder:
        walks.main(folder)
        charts.main(Path(folder) / "neutral.csv")
        for name in ("neutral.csv", "excess.csv"):
            if (Path(folder) / name).read_bytes() != (records / name).read_bytes():
                raise RuntimeError("Regenerated ledger differs from " + name)
    chords.main()


if __name__ == "__main__":
    main()
