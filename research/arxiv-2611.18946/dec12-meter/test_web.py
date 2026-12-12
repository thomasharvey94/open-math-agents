"""Compare all offline charts with the rational replay using Chrome and Playwright."""
import csv
from fractions import Fraction as Q
from pathlib import Path
from playwright.sync_api import sync_playwright
from lag import run_day,days,WINDOW,TARGETS

root=Path(__file__).resolve().parent
with (root/"lag.csv").open() as f:
    data={(r["date"],int(r["goal_kW"]),int(r["defer"])):r for r in csv.DictReader(f)}
records=list(days())
with sync_playwright() as engine:
    browser=engine.chromium.launch(headless=True,channel="chrome")
    page=browser.new_page(offline=True)
    errors=[]
    page.on("pageerror",lambda error:errors.append(str(error)))
    for w in (1280,375):
        page.set_viewport_size({"width":w,"height":900})
        page.goto((root/"warehouse.html").as_uri())
        assert page.evaluate("document.documentElement.scrollWidth<=innerWidth")
        assert "115.124" in page.text_content("#cards")
        assert "10.124" in page.text_content("#story")
        page.click("#may")
        assert page.locator("#day option:checked").text_content()=="2017-05-28"
        page.click("#reset")
        page.click("#prev")
        assert page.text_content("#focus")
        page.click("#next")
        page.locator("#slot").press("ArrowRight")
        assert "12:45" in page.text_content("#focus")
        page.select_option("#goal","60")
        page.click("#reset")
        assert "90 kW" in page.text_content("#note")
        assert "115.124" in page.text_content("#cards")
    count=0
    for g in TARGETS:
        page.select_option("#goal",str(g))
        charts=page.evaluate("data")
        assert len(charts)==len(records)-WINDOW
        for i,chart in enumerate(charts,WINDOW):
            day,loads=records[i]
            assert chart["date"]==day
            for j in range(2):
                row=data[day,g,j]
                power,_=run_day(loads,records[i-1][1][-1],Q(g),bool(j))
                projected=chart["series"][j+1]
                assert len(projected)==96
                assert abs(max(projected)-float(Q(row["grid_kW"])))<1e-8
                assert abs(chart["loss"][j+1]-float(Q(row["loss_kWh"])))<1e-8
                assert max(abs(float(a)-b) for a,b in zip(power,projected))<1e-8
                count+=len(projected)
    assert not errors,errors
    print("Desktop and mobile passed.",count,"simulated intervals checked.")
    browser.close()
