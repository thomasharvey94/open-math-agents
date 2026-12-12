"""Compare the offline browser implementation with the Python checker."""
from pathlib import Path
from random import Random
from playwright.sync_api import sync_playwright
from readout import analyze

here=Path(__file__).resolve().parent

def check_series(page, images):
    data=page.evaluate("""images=>images.map(([one,two])=>{
        const A=series(new Set(one.map(p=>key(...p))),18);
        const B=series(new Set(two.map(p=>key(...p))),18);
        return A.map((a,j)=>{
            const row=detail(a,B[j]);
            return [row.a,row.b,row.shared,[row.distance,row.total]].map(xs=>xs.map(String));
        });
    })""",images)
    count=0
    for (a,b), seq in zip(images,data,strict=True):
        for n,(X,Y,R,Z) in enumerate(seq):
            result=analyze(set(a),set(b),n,10**50)
            assert list(map(int,Z))==[result["distance"],result["walks"]]
            for arr,name in [(X,"first"),(Y,"second"),(R,"ambiguous_observation")]:
                assert {i:int(x) for i,x in enumerate(arr) if int(x)}==result[name]
            count+=1
    return count


if __name__=="__main__":
    with sync_playwright() as p:
        browser=p.chromium.launch(channel="chrome",headless=True)
        page=browser.new_page(offline=True)
        errors=[]
        page.on("pageerror",lambda e:errors.append(str(e)))
        for width in (1280,375):
            page.set_viewport_size({"width":width,"height":960})
            page.goto((here/"readout.html").as_uri())
            assert page.evaluate("document.documentElement.scrollWidth<=innerWidth")
            assert page.text_content("#safe")=="1,399"
            assert page.text_content("#headline")=="Patterns distinguishable"
            page.click("#break")
            assert page.text_content("#headline")=="Ambiguity possible"
            assert page.locator("#head th").count()==5
            page.fill("#errors","-1")
            assert page.text_content("#err")
            page.click("#delay")
            assert page.text_content("#headline")=="Identical readings"
            page.select_option("#length","30")
            assert page.text_content("#safe")=="18,868,849"
            assert page.evaluate("document.documentElement.scrollWidth<=innerWidth")
            page.click("#mixed")
            assert page.text_content("#headline")=="Identical readings"
            page.select_option("#length","12")
            assert page.text_content("#safe")=="53"
            page.click("#five")
            assert page.text_content("#headline")=="Identical readings"
            page.select_option("#length","16")
            assert page.text_content("#safe")=="234"
            page.click("#reflect")
            assert "Global reflection" in page.text_content("#best")
            page.click("#mirror")
            assert "same" in page.text_content("#best")
            page.select_option("#size","3")
            assert page.text_content("#notice")
            page.click("#cleara")
            page.click("#clearb")
            page.select_option("#size","3")
            page.click('#a [aria-label="A (0, 0)"]')
            page.select_option("#length","0")
            assert page.text_content("#safe")=="0"
            page.click("#copy")
            assert "same" in page.text_content("#best")
            page.select_option("#size","14")
            assert page.evaluate("document.documentElement.scrollWidth<=innerWidth")
        rng=Random(462058)
        def image():
            return [(x,y) for x in range(10) for y in range(10) if rng.randrange(7)==0]
        images=[(image(),image()) for _ in range(24)]
        count=check_series(page,images)
        assert not errors,errors
        browser.close()
    print("Desktop and mobile passed.",count,"exact histogram pairs and ambiguity witnesses checked.")
