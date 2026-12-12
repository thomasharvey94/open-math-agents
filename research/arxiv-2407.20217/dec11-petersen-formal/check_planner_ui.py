"""Optional browser smoke test. Requires playwright and a Chrome installation."""
from pathlib import Path
import json
import tempfile
from playwright.sync_api import sync_playwright
from outage_core import analyze, benchmark

def check():
    here = Path(__file__).resolve().parent
    with sync_playwright() as api, tempfile.TemporaryDirectory() as tmp:
        browser = api.chromium.launch(channel="chrome",headless=True)
        page = browser.new_page(viewport={"width":1250, "height":900})
        errors = []
        page.on("pageerror", lambda err: errors.append(str(err)))
        page.goto((here/"outage-planner.html").as_uri())
        assert page.locator("#c2").inner_text() == "672"
        assert page.locator("#c3").inner_text() == "7,180"
        page.screenshot(path=str(here/"desktop-check.png"))
        page.locator("#mode").select_option("cluster")
        assert page.locator("#c3").inner_text() == "7,167"
        page.locator("#mode").select_option("spread")
        page.locator("#rate").fill("99.996")
        assert "at equal pairs" in page.locator("#test").inner_text()
        for control, expected in (("double",False), ("split",True), ("isolate",False), ("reset",True)):
            page.locator("#"+control).click()
            assert ("All sites connected" in page.locator("#status").inner_text()) == expected
        page.locator("#e0").press("Enter")
        page.locator("#e0").press("Space")
        assert "disconnected" in page.locator("#status").inner_text()
        with page.expect_download() as d:
            page.locator("#download").click()
        file = Path(tmp)/"net.json"
        d.value.save_as(file)
        net = json.loads(file.read_text())
        result = analyze(net)
        assert not result["outages"][0]["connected"]
        assert result["connected_counts"] == analyze(benchmark(33,spread=True))["connected_counts"]
        page.set_viewport_size({"width":390, "height":844})
        page.locator("#reset").click()
        page.screenshot(path=str(here/"mobile-check.png"),full_page=True)
        for n in list(range(10,25))+[33, 100, 100000]:
            page.locator("#sites").fill(str(n))
            rows = page.locator("#counts tr td:nth-child(2)").all_text_contents()
            assert list(map(lambda x:int(x.replace(",","")),rows)) == analyze(benchmark(n,spread=True))["connected_counts"]
            assert page.evaluate("document.documentElement.scrollWidth <= window.innerWidth")
        assert not errors, errors
        print("Controls, graph, JSON export, mobile layout and 18 budgets passed")
        browser.close()

if __name__ == "__main__":
    check()
