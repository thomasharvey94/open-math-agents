"""Local smoke test using a temporary, offline Chromium profile."""
from pathlib import Path
import os
from field_checks import load,read,design
from drift_threshold import critical
from fractions import Fraction as Q
from playwright.sync_api import sync_playwright

here=Path(__file__).resolve().parent
chrome=Path("C:/Program Files/Google/Chrome/Application/chrome.exe")
with sync_playwright() as pw:
    kwargs = {"executable_path": str(chrome)} if chrome.is_file() else {}
    browser=pw.chromium.launch(headless=True, **kwargs)
    tab=browser.new_page(viewport={"width":1240,"height":1040},offline=True)
    tab.set_default_timeout(3500)
    errors=[]
    tab.on("pageerror",lambda e: errors.append(str(e)))
    tab.goto((here/'TransectPlanner.html').as_uri())
    def check_peak(x):
        assert tab.locator('#err').is_hidden(),tab.locator('#err').inner_text()
        text=tab.locator('#peak').inner_text().split()[0]
        assert text==str(x),text
        assert tab.evaluate('document.documentElement.scrollWidth <= innerWidth')
    check_peak(6.25)
    print(tab.locator('#why').inner_text(),tab.locator('#risk').inner_text())
    if os.getenv('PREVIEW'): tab.screenshot(path=here/'desktop.png')
    for i,h in enumerate([6.25,6,6,5.5]):
        tab.locator('#steps button').nth(i).click()
        check_peak(h)
    assert 'Below' in tab.locator('#status').inner_text()
    tab.locator('#clear').click()
    check_peak(6.25)
    tab.locator('#stops button').nth(2).click()
    check_peak(6)
    tab.locator('#logged').click()
    check_peak(5.75)
    tab.locator('#faults').fill("0")
    tab.locator('#faults').press('Tab')
    check_peak(4.5)
    tab.locator('#edit summary').click()
    tab.locator('#rows').fill("3,1,0,0,0")
    tab.locator('#apply').click()
    assert tab.locator('#err').is_visible()
    tab.locator('#reset').click()
    check_peak(6.25)
    tab.set_viewport_size({"width":375,"height":850})
    tab.wait_for_timeout(150)
    check_peak(6.25)
    if os.getenv('PREVIEW'): tab.screenshot(path=here/'mobile.png',full_page=True)
    tab.locator('#budget summary').click()
    assert tab.locator('#price').inner_text()=="31 units"
    assert tab.locator('#bought tr').count()==6
    with tab.expect_download() as f:
        tab.locator('#export').click()
    assert design(load(read(f.value.path()))).cost==31
    tab.locator('#comparecost button').first.click()
    assert tab.locator('#price').inner_text()=="14 units"
    tab.locator('#comparecost button').nth(3).click()
    assert tab.locator('#price').inner_text()=="No plan"
    tab.locator('#offers').fill("Broken input")
    assert tab.locator('#costerror').is_visible()
    assert tab.locator('#export').is_disabled()
    tab.locator('#restoreCost').click()
    assert tab.locator('#price').inner_text()=="31 units"
    if os.getenv('PREVIEW'): tab.locator("#budget").screenshot(path=here/'cost-mobile.png')
    for width in [320,560,920,1024]:
        tab.set_viewport_size({"width":width,"height":840})
        check_peak(6.25)
    if os.getenv('PREVIEW'): tab.locator("#budget").screenshot(path=here/'cost-desktop.png')
    tab.locator("#timebox summary").click()
    tab.locator("#timedemo").click()
    check_peak(6.05)
    assert tab.locator("#breakrate").inner_text()=="1/12"
    assert tab.locator("#price").inner_text()=="11 units"
    with tab.expect_download() as saved:
        tab.locator("#export").click()
    record=read(saved.value.path())
    assert critical(record)==Q(1,12)
    assert design(load(record)).cost==11
    assert load(record).route.maximum(1).peak==Q(121,20)
    tab.locator("#drift").fill("0.08")
    tab.locator("#drift").press("Tab")
    check_peak(5.99)
    assert tab.locator("#price").inner_text()=="0 units"
    tab.locator("#timeclear").click()
    check_peak(5.75)
    assert not errors,errors
    print("Browser tests passed")
    browser.close()
