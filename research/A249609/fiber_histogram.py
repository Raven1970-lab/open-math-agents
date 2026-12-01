"""Simultaneous binary quotient parities by histogramming affine offsets.

This is a small, independent reference implementation for odd h and radices X <= h.
It uses only the Python standard library. Run this file to check against ordinary
integer division, including inputs with nonuniform binary block widths.
"""
from collections import defaultdict
from random import Random


def summarize_fibers(base_divisor, h, start, blocks):
    """Return the common remainder, affine slope and offset, and the h parity bits."""
    if not (base_divisor > 0 and h > 0 and h % 2 and 0 <= start < base_divisor):
        raise ValueError("invalid divisor or starting remainder")
    counts = defaultdict(dict)
    r, slope, offset = start, 1 % h, 0
    for width, digit in blocks:
        radix = 1 << width
        if not (width >= 0 and radix <= h and 0 <= digit < radix):
            raise ValueError("the reference algorithm requires a binary radix at most h")
        u, r = divmod(radix * r + digit, base_divisor)
        corresponding = counts[slope, radix]
        if u not in corresponding:
            corresponding[u] = bytearray(h)
        corresponding[u][offset] ^= 1
        slope, offset = radix * slope % h, (radix * offset + u) % h

    result = bytearray(h)
    for (phase, radix), grouped in counts.items():
        aggregate = bytearray(h)
        for histogram in grouped.values():
            for t, bit in enumerate(histogram):
                aggregate[t] ^= bit
        prefix = [0]
        for bit in aggregate + aggregate:
            prefix.append(prefix[-1] ^ bit)

        # M_0 is constant on the inverse images of the radix possible quotients.
        partial = bytearray(h)
        for quotient in range(radix):
            if quotient.bit_count() % 2 == 0:
                continue
            left = (h * quotient + radix - 1) // radix
            right = (h * (quotient + 1) + radix - 1) // radix
            span = right - left
            for y in range(h):
                a = (left - y) % h
                partial[y] ^= prefix[a + span] ^ prefix[a]

        # M_v differs from M_(v-1) only at s = -v / radix (mod h).
        cumulative = bytearray(h)
        inverse = pow(radix, -1, h)
        for v in range(radix - 1, 0, -1):
            if v in grouped:
                for t, bit in enumerate(grouped[v]):
                    cumulative[t] ^= bit
            s = -v * inverse % h
            new_q = (radix * s + v) // h
            if (new_q.bit_count() ^ (new_q - 1).bit_count()) & 1:
                for y in range(h):
                    partial[y] ^= cumulative[(s - y) % h]
        for s in range(h):
            result[s] ^= partial[phase * s % h]
    return r, slope, offset, result


def direct_checks():
    rng = Random(249609)
    total_fibers = 0
    for h in (3, 5, 9, 13, 25, 33, 65, 105, 325):
        for _ in range(12):
            divisor = rng.randrange(2, 400)
            start = rng.randrange(divisor)
            blocks = []
            for _ in range(rng.randrange(2, 31)):
                width = rng.randrange(1, min(5, h.bit_length() - 1) + 1)
                blocks.append((width, rng.randrange(1 << width)))
            r, slope, offset, bits = summarize_fibers(divisor, h, start, blocks)
            for s in range(h):
                value = s * divisor + start
                for width, digit in blocks:
                    value = (value << width) + digit
                q, exact_r = divmod(value, divisor * h)
                assert r + divisor * ((slope * s + offset) % h) == exact_r
                assert bits[s] == (q.bit_count() & 1)
                total_fibers += 1
    return total_fibers


if __name__ == "__main__":
    print(f"{direct_checks()} fiber divisions and quotient parities agree")
