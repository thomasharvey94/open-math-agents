from pathlib import Path
from playwright.sync_api import sync_playwright
with sync_playwright() as p:
    browser=p.chromium.launch(channel="chrome",headless=True)
    page=browser.new_page(offline=True)
    errors=[]
    page.on('pageerror',lambda e:errors.append(str(e)))
    page.set_default_timeout(2500)
    for width in [390,1280]:
        page.set_viewport_size({"width":width,"height":870})
        page.goto(Path(__file__).with_name("lab.html").as_uri())
        assert "11 / 256" in page.inner_text("#over")
        page.click("#slow")
        assert "18 / 256" in page.inner_text("#over")
        page.locator("#profiles button").first.click()
        assert "29 / 256" in page.inner_text("#over")
        for mode in ["energy","mri","ct"]:
            page.click("[data-mode="+mode+"]")
            assert page.evaluate("document.documentElement.scrollWidth<=innerWidth"),mode
            if mode=="mri":
                page.click("#even")
                assert page.inner_text("#manswer")=="No guarantee"
                page.click("#odd")
                assert page.inner_text("#manswer")=="Yes"
                page.locator("#eps").press("End")
                assert page.inner_text("#manswer")=="No guarantee"
                assert page.evaluate("""()=>{
                 const pixels=id=>document.getElementById(id).getContext("2d").getImageData(0,0,64,64).data;
                 const a=pixels("ma"),b=pixels("mb"),f=pixels("fold");
                 for(let i=0;i<4096;i++){
                   const j=(i+2048)%4096;
                   if(a[4*i]+a[4*j]!==b[4*i]+b[4*j]||Math.abs(2*f[4*i]-a[4*i]-a[4*j])>1)return false;
                 }return true}""")
            if mode=="ct":
                page.click("#diags")
                assert page.inner_text("#canswer")=="No guarantee"
                page.click("#pair")
                assert page.inner_text("#canswer")=="Yes"
                page.check("#erased")
                assert page.inner_text("#canswer")=="No guarantee"
                page.click("#triple")
                assert page.inner_text("#canswer")=="Yes"
                page.uncheck("#erased")
                assert page.evaluate("""()=>{for(let i=0;i<64;i++){
                   view=i;ct();if(document.querySelectorAll("#bins rect").length!==c.plans[i].bins)return false;
                   for(let j=0;j<=12;j++){$("errors").value=j;ct();if(($("canswer").textContent==="Yes")!==(j<=c.plans[i].errors))return false}
                }return true}""")
        assert not errors,errors
    browser.close()
print("Mobile and desktop passed. All CT plans, MRI folded pixels and battery comparisons checked.")
