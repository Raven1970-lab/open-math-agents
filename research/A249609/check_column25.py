"""Recompute an entry in the column-25 residual table using ordinary long division."""
import argparse
import json
from pathlib import Path
from verify_trace import calculate


def check_one(index, directory):
    data = json.loads((directory / "column25.json").read_bytes())
    residue = index % data["starting_period"]
    if str(residue) not in data["classes"]:
        raise ValueError("this table only contains the 51 original residual classes")
    canonical = index % data["period"]
    row = next(x for x in data["classes"][str(residue)] if x[0] == canonical)
    exponent = data["initial_exponent"] + data["exponent_step"] * canonical
    result = calculate(25, exponent)
    if result["mask"] != row[1] or result["parity"] != row[2]:
        raise ValueError("independent division and the published table disagree")
    return canonical, row[2]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=int)
    parser.add_argument("--directory", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    i, parity = check_one(args.index, args.directory)
    print(f"column 25, i = {i} modulo 17325, binary Hamming parity = {parity}")
