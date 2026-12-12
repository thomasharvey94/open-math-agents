"""Build or check the offline four-site maintenance lab. Run with --embed after data edits."""
import argparse
import json
from fractions import Fraction
from pathlib import Path

import maintenance_risk as risk

HERE = Path(__file__).resolve().parent
LAB = HERE / "maintenance-lab.html"
START = '<script id="data" type="application/json">'
END = '</script>'


def integer(x):
    assert x.denominator == 1, x
    return x.numerator


def encode(model, record):
    """Store prices in halves and scenario masses in 1/20,000 units."""
    assert Fraction(record["base_price"]) == 0
    price = [integer(2 * Fraction(record["prices"][e])) for e in model.events]
    rows = [[sum(1 << model.events.index(e) for e in row["events"]),
             integer(20000 * Fraction(row["mass"]))] for row in record["adverse"]]
    for i in range(2):
        if model.q[i] == Fraction(2, 10000) and price[i]:
            # A larger cap can be used up entirely on this one-event row.
            assert price[i] == 2 and [1 << i, 4] in rows
    return [price, rows]


def build():
    obj = risk.read(HERE / "maintenance-example.json")
    model = risk.Model(obj)
    assert model.q == [Fraction(i, 10000) for i in [30, 10, 1, 1, 1, 1, 1, 1]]
    expected = risk.read(HERE / "maintenance-results.json")
    pairs = risk.read(HERE / "maintenance-comparisons.json")
    risk.verify(model, expected)
    risk.verify(model, pairs, compare=True)
    data = {"model": obj, "templates": []}
    for duct in range(3):
        for road in range(3):
            model.q[:2] = [Fraction(x, 10000) for x in (duct, road)]
            individual = risk.solve(model)
            comparisons = risk.solve(model, compare=True)
            risk.verify(model, individual)
            risk.verify(model, comparisons, compare=True)
            block = {}
            for i, job in enumerate(model.plans):
                block[str(i)] = encode(model, individual[job])
                for j, other in enumerate(model.plans):
                    if i and j and i != j:
                        block[f"{i}:{j}"] = encode(model, comparisons[job][other])
            data["templates"].append(block)
    return data


def browser_check(data, screenshots):
    from playwright.sync_api import sync_playwright

    with sync_playwright() as api:
        browser = api.chromium.launch(channel="chrome", headless=True)
        page = browser.new_page(viewport={"width": 1320, "height": 930})
        page.context.set_offline(True)
        errors, remote = [], []
        page.on("pageerror", lambda e: errors.append(str(e)))
        page.on("request", lambda r: remote.append(r.url) if r.url.startswith("http") else None)
        page.goto(LAB.as_uri())
        assert page.locator("#probability").inner_text() == "0.33%"
        assert page.locator("#status").inner_text() == "Connected"
        if screenshots:
            page.screenshot(path=str(screenshots / "lab-desktop.png"), full_page=True)
        # Check the JavaScript table and interval extensions against the original reports.
        results = risk.read(HERE / "maintenance-results.json")
        pairs = risk.read(HERE / "maintenance-comparisons.json")
        names = ["Baseline", *data["model"]["plans"]]
        for key in data["templates"][0]:
            numbers = list(map(int, key.split(":")))
            rec = page.evaluate("key => certificate(key, 30, 10)", key)
            if len(numbers) == 1:
                record = results[names[numbers[0]]]
                field = "worst_disconnect"
            else:
                record = pairs[names[numbers[0]]][names[numbers[1]]]
                field = "worst_excess"
            assert rec["total"] == Fraction(record[field]) * 20000
            if len(numbers) == 1:
                expected = encode(risk.Model(data["model"]), record)
                assert rec["price"] == expected[0] and sorted(rec["rows"]) == sorted(expected[1])
        # Each certificate checks all 256 scenarios, marginals and matching bounds.
        count = page.evaluate("""() => {
          let count=0;
          for(let a=0;a<=40;a++) for(let b=0;b<=40;b++)
            for(const key of Object.keys(DATA.templates[0])) {
              certificate(key,a,b);
              count++;
            }
          return count;
        }""")
        assert count == 41 * 41 * 26
        page.locator("#rows button").first.click()
        assert page.locator("#status").inner_text() == "Disconnected"
        assert page.locator(".link.failed").count() == 2
        assert page.locator(".link.planned").count() == 1
        page.locator("#clear").click()
        assert page.locator("#status").inner_text() == "Connected"
        page.locator("#job").select_option("3")
        page.locator("#against").select_option("4")
        assert page.locator("#probability").inner_text() == "0.03%"
        assert page.locator("#mass").inner_text() == "2"
        page.locator("#rows button").nth(1).click()
        assert page.locator("#status").inner_text() == "Disconnected"
        assert "stays connected" in page.locator("#state").inner_text()
        page.locator("#duct").fill("0")
        page.locator("#road").fill("0")
        assert page.locator("#probability").inner_text() == "0.02%"
        page.locator("#jobs button").last.click()
        page.locator("#duct").fill("40")
        page.locator("#road").fill("40")
        assert page.locator("#probability").inner_text() == "0.82%"
        page.locator("#reset").click()
        assert page.locator("#probability").inner_text() == "0.33%"
        for width in (320, 390, 768, 980, 1240):
            page.set_viewport_size({"width": width, "height": 844})
            for job in range(6):
                page.locator("#job").select_option(str(job))
                assert page.evaluate("document.documentElement.scrollWidth <= window.innerWidth")
        page.set_viewport_size({"width": 390, "height": 844})
        page.locator("#reset").click()
        page.locator("#rows button").first.click()
        if screenshots:
            page.screenshot(path=str(screenshots / "lab-mobile.png"), full_page=True)
        assert not errors and not remote, (errors, remote)
        browser.close()
        print(f"{count:,} certificates passed, including all slider positions and comparisons.")
        print("Default reports, replay, reset, mobile widths and offline operation passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--embed", action="store_true", help="Refresh inline model and certificates")
    parser.add_argument("--screenshots", type=Path, help="Optional existing directory for layout review")
    args = parser.parse_args()
    data = build()
    source = LAB.read_text(encoding="utf-8")
    before, rest = source.split(START)
    embedded, after = rest.split(END, 1)
    if args.embed:
        embedded = json.dumps(data, separators=(",", ":")).replace("<", r"\u003c")
        LAB.write_text(before + START + embedded + END + after, encoding="utf-8")
    assert json.loads(embedded) == data, "Refresh the embedded model with --embed"
    browser_check(data, args.screenshots)


if __name__ == "__main__":
    main()
