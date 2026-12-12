// Runs without browser access or package dependencies under Node.js.
const fs = require('node:fs');
const path = require('node:path');
const vm = require('node:vm');
const assert = require('node:assert/strict');
const html = fs.readFileSync(path.join(__dirname,'battery.html'),'utf8');
const blocks = [...html.matchAll(/<script[^>]*>([\s\S]*?)<\/script>/g)];
assert.equal(blocks.length,2);
for (const match of blocks) new vm.Script(match[1]);
const model = vm.runInNewContext(blocks[0][1]+'\nPlanner');
function verify(s,cap,base){
  const committed=model.calculate(s,'lo',true);
  const alternate=model.calculate(s,'hi',true);
  assert.deepEqual(committed.flow,alternate.flow);
  assert.deepEqual(committed.x,alternate.x);
  assert(Math.abs(committed.peak-Math.max(cap,...s.rows.map(r=>r.hi-r.lo)))<1e-8);
  for(const path of ['mid','lo','hi']){
    const out=model.calculate(s,path);
    assert(Math.abs(out.peak-cap)<1e-8,JSON.stringify({s,out,cap}));
    assert(Math.abs(out.nominal-base)<1e-8);
    assert(out.lost>=-1e-9&&Math.abs(out.x.at(-1)-s.x)<1e-8);
    for(let i=0;i<s.rows.length;i++){
      assert(out.grid[i]>=-1e-8&&out.grid[i]<=cap+1e-8);
      assert(out.flow[i]>=-s.C-1e-8&&out.flow[i]<=s.D+1e-8);
      assert(out.x[i]>=-1e-8&&out.x[i]<=s.B+1e-8);
    }
  }
}
const cases=process.argv.includes('--stdin')?JSON.parse(fs.readFileSync(0,'utf8')):[];
for (const [name,robust,nominal] of [
  ['day',9,8],['losses',9.2,8.2],['peaks',9,9],['durations',6.8,6.8],['recharge',1600/281,1600/281]
]){
  const d=JSON.parse(fs.readFileSync(path.join(__dirname,name+'.json'),'utf8'));
  const rows=d.demand.map((v,i)=>({h:d.hours?.[i]??1,mid:v,lo:d.low?.[i]??v,hi:d.high?.[i]??v}));
  cases.push([{B:d.capacity,C:d.charge,D:d.discharge,x:d.initial,ec:d.eta_charge??1,ed:d.eta_discharge??1,rows},robust,nominal]);
}
if(process.argv.includes("--sizing")){
  const checks=JSON.parse(fs.readFileSync(0,"utf8"));
  for(const [s,target,result] of checks){
    const actual=model.design(s,target);
    assert.equal(actual.possible,result.possible);
    if(!actual.possible){assert.equal(actual.reason,result.reason);continue;}
    assert.equal(actual.works,result.works_as_configured);
    assert(Math.abs(actual.capacity-result.least_capacity_kWh)<1e-9);
    assert(Math.abs(actual.start-result.minimum_start_kWh)<1e-9);
    assert(Math.abs(actual.room-result.minimum_headroom_kWh)<1e-9);
    for(const x of [actual.first,actual.last]){
      const selected={...s,B:actual.size,x};
      assert(model.design(selected,target).works);
      assert(model.calculate(selected).peak<=target+1e-9);
    }
  }
  console.log(checks.length+" sizing problems cross-checked against exact Python output.");
}
for (const c of cases)verify(...c);
console.log(cases.length+' examples checked on three demand paths each.');
const study=JSON.parse(fs.readFileSync(path.join(__dirname,"sanctuary-results.json"),"utf8"));
const office=JSON.parse(html.split("const office=")[1].split(";")[0]);
function fraction(f){
  const [a,b=1]=String(f).split("/").map(Number);
  return a/b
}
for(const trial of study.trials){
  const f=office.forecast;
  const rows=f.demand.map((v,i)=>({h:0.5,lo:0,mid:v,hi:Number((f.high[i]*(1+fraction(trial.upper_padding))).toFixed(4))}));
  const s={B:200,x:trial.initial_kWh,C:100,D:100,ec:0.9,ed:0.9,rows};
  for(const day of trial.days){
    const result=model.calculate(s,office.held[day.date]);
    assert.equal(result.misses,day.miss_count);
    assert(Math.abs(result.miss-fraction(day.miss_kW))<1e-9);
    assert(Math.abs(Math.max(...result.grid)-fraction(day.observed_peak_kW))<1e-9);
    assert(Math.abs(result.lost-fraction(day.simulated_loss_kWh))<1e-9);
    assert(Math.abs(result.peak-fraction(trial.least_guarded_cap_kW))<1e-9);
    assert(result.bound>=Math.max(...result.grid)-1e-9);
    assert.equal(result.x.at(-1),trial.initial_kWh);
  }
}
console.log("Verified the 20 measured-day simulations.");

