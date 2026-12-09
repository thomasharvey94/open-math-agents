"""Read four experimental measurements from Zhang and Xia (2023), Figure 2(a).

Supply the publisher's PDF for doi:10.1017/jfm.2023.600 on the command line.
The output reads vector marker centers in logarithmic coordinates. Reading
bounds reflect the specified graphical tolerance, independent of experimental error.
"""
import argparse
from hashlib import sha256
from math import log10
from pathlib import Path


PDF_SHA256 = "58eb547dd307c3c1eaaff48b0a7a86eeb5fc9202a3a927a509879ca8b24cc77e"


def log_value(position, ticks, exponents):
    mean_x = sum(ticks) / len(ticks)
    mean_y = sum(exponents) / len(exponents)
    slope = (sum((x - mean_x) * (y - mean_y) for x, y in zip(ticks, exponents))
             / sum((x - mean_x)**2 for x in ticks))
    prediction = lambda x: mean_y + slope * (x - mean_x)
    if max(abs(prediction(x) - y) for x, y in zip(ticks, exponents)) > .003:
        raise ValueError("axis calibration failed")
    return 10**prediction(position), 10**(abs(slope) * .25 + .003)


def read_measurements(pdf):
    import pymupdf
    if sha256(pdf.read_bytes()).hexdigest() != PDF_SHA256:
        raise ValueError("expected the published version with the recorded SHA-256")
    with pymupdf.open(pdf) as doc:
        page = doc[4]
        if "Figure 2." not in page.get_text():
            raise ValueError("unexpected page")
        drawings = page.get_drawings()
    # Major bottom and left ticks of panel (a), as checked against their printed labels.
    xticks = sorted(x["rect"].x0 for x in drawings
                    if 165.8 < x["rect"].y1 < 166.1 and 7.2 < x["rect"].height < 7.6
                    and x["rect"].width < .01)
    yticks = sorted((x["rect"].y0 for x in drawings
                     if 106.3 < x["rect"].x0 < 106.5 and 7.2 < x["rect"].width < 7.6
                     and x["rect"].height < .01 and 75 < x["rect"].y0 < 160), reverse=True)
    if (len(xticks), len(yticks)) != (5, 3):
        raise ValueError("unexpected axis ticks")
    points = {".05": [], ".10": []}
    for x in drawings:
        r = x["rect"]
        if not (200 < r.x0 < 398 and 75 < r.y0 < 158):
            continue
        if x["type"] == "fs" and x["color"] == (1., 0., 0.) and 4.5 < r.width < 5.1:
            series = ".10"
        elif (x["type"] == "f" and x["fill"] and x["fill"][1] == 1
              and .68 < x["fill"][0] < .70 and 6 < r.width < 6.5):
            series = ".05"
        else:
            continue
        ra, rx = log_value((r.x0+r.x1)/2, xticks, range(5, 10))
        nu, ry = log_value((r.y0+r.y1)/2, yticks, range(3))
        points[series].append((ra, nu, rx, ry))
    if [len(points[s]) for s in (".05", ".10")] != [15, 27]:
        raise ValueError("unexpected marker counts")
    for target in (1.1e8, 1e9):
        for aspect, rows in points.items():
            ra, nu, rx, ry = min(rows, key=lambda row: abs(log10(row[0]/target)))
            print(f"aspect {aspect}, Ra {ra:.3g}, Nu {nu:.3g}; "
                  f"graph-reading factors {rx:.4f} and {ry:.4f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", type=Path)
    read_measurements(parser.parse_args().pdf)
