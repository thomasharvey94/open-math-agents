"""Offline browser tests. Needs Python Playwright and Chrome."""
from pathlib import Path
import json
from random import Random
from playwright.sync_api import sync_playwright
from reserve import read, solve, verify

here=Path(__file__).resolve().parent
url=(here/"coverage.html").as_uri()
sample=read(here/"response-times.json")
with sync_playwright() as driver:
    browser=driver.chromium.launch(channel="chrome",headless=True)
    page=browser.new_page(accept_downloads=True,offline=True)
    errors=[]
    page.on("pageerror",lambda e:errors.append(str(e)))
    for width in (1280,375):
        page.set_viewport_size({"width":width,"height":940})
        page.goto(url)
        assert page.evaluate("document.documentElement.scrollWidth<=innerWidth")
        assert page.text_content("#time")=="19 min"
        page.click("#try")
        assert page.locator("#people input:checked").count()==1
        assert "19 min" in page.text_content("#result")
        page.click("#clear")
        assert "16 min" in page.text_content("#result")
        for q,t in enumerate([16,19,32,None]):
            page.select_option("#q",str(q))
            with page.expect_download() as f:
                page.click("#report")
            report=read(f.value.path())
            verify(sample,q,report)
            assert report["minutes"]==t
        page.select_option("#q","1")
        cell=page.locator("#matrix input").nth(0)
        cell.fill("-1")
        assert page.locator("#report").is_disabled()
        cell.fill("")
        assert page.text_content("#time")=="28 min"
        page.click("#reset")
        assert page.text_content("#time")=="19 min"
        with page.expect_download() as f:
            page.click("#save")
        assert read(f.value.path())==sample
        def upload(table):
            page.set_input_files("#import",dict(name="test.json",mimeType="application/json",
                                               buffer=json.dumps(table).encode("utf-8")))
            page.wait_for_function("document.querySelector('#model').textContent==='test.json'")
        odd={"<b>literal</b>":{"__proto__":0,"constructor":0,"👩":12,"\ue000":3}}
        upload(odd)
        assert not page.locator("#matrix b").count()
        assert page.text_content("#time")=="0 min"
        verify(odd,1,page.evaluate("report"))
        page.click("#reset")
        upload({"J":{}})
        assert page.text_content("#time")=="No cover"
        verify({"J":{}},1,page.evaluate("report"))
    rng=Random(1234)
    cases=[]
    for i in range(1200):
        w=rng.randint(1,11)
        table={str(j):{str(i):rng.randrange(25) for i in range(w) if rng.random()<.63}
               for j in range(rng.randint(1,8))}
        cases.append((table,rng.randrange(5)))
    answers=page.evaluate("input=>input.map(([t,q])=>solve(t,q))",cases)
    assert len(answers)==len(cases)
    for (table,q),report in zip(cases,answers):
        verify(table,q,report)
        assert solve(table,q)["minutes"]==report["minutes"]
    assert not errors,errors
    browser.close()
print("Desktop and mobile passed. Verified 1,200 random browser certificates in Python.")
