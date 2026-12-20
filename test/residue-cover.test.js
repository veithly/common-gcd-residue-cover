'use strict';

const test=require('node:test');
const assert=require('node:assert/strict');
const {maxCommonGcdCoverage,expandWitness}=require('../index.js');
function ensure(ok,why){assert.ok(ok,why);}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function min(a,b){return a<b?a:b;}

function pop(v){v=v-((v>>>1)&0x55555555);v=(v&0x33333333)+((v>>>2)&0x33333333);return Math.imul((v+(v>>>4))&0x0f0f0f0f,0x01010101)>>>24;}
function subsetMasks(m,L){
 const n=1<<m,l=Math.ceil(L/32),basis=Array.from({length:l},()=>new Uint32Array(m));
 for(let x=0;x<L;x++)basis[x>>>5][x%m]|=1<<(x&31);
 const w=new Uint8Array(n),tbl=Array.from({length:l},()=>new Uint32Array(n));
 for(let j=1;j<n;j++){
   const b=j&-j,t=j^b,r=31-Math.clz32(b);w[j]=w[t]+1;
   for(let i=0;i<l;i++)tbl[i][j]=tbl[i][t]|basis[i][r];
 }
 return {n,w,tbl,l};
}
function literalTripleOracle(ds,L){
 const [a,b,c]=ds,X=subsetMasks(a,L),Y=subsetMasks(b,L),Z=subsetMasks(c,L),best=new Uint16Array((a+1)*(b+1)*(c+1));
 const idx=(i,j,k)=>(i*(b+1)+j)*(c+1)+k;
 for(let i=0;i<X.n;i++)for(let j=0;j<Y.n;j++)for(let k=0;k<Z.n;k++){
   let w=0;for(let t=0;t<X.l;t++)w+=pop(X.tbl[t][i]|Y.tbl[t][j]|Z.tbl[t][k]);
   const z=idx(X.w[i],Y.w[j],Z.w[k]);if(w>best[z])best[z]=w;
 }
 return {best,idx,subsets:X.n*Y.n*Z.n};
}
function literalCoverage(L,phases){
 let count=0;for(let x=0;x<L;x++)if(phases.some(([d,r])=>BigInt(x)%d===r))count++;return count;
}
function verifyWitness(L,sol,phase){
 const seen=new Set(),cnt=Array(sol.d.length).fill(0n);
 for(const [d,r] of phase){
   const i=sol.d.indexOf(d),key=d+":"+r;
   ensure(i>=0&&0n<=r&&r<d,"phase range");
   if(sol.distinct)ensure(!seen.has(key),"distinct witness");
   seen.add(key);cnt[i]++;
 }
 ensure(cnt.every((x,i)=>x===(sol.mode==="exact"?sol.ask[i]:sol.k[i])),"witness counts");
 ensure(BigInt(literalCoverage(L,phase))===sol.coveredInLeastPeriod,"literal witness coverage");
}
function allAssignments(cap,g){
 const out=[],buf=[];
 function go(i,total){
  if(i===g){out.push({total,a:buf.slice()});return;}
  for(let k=0;k<=cap;k++){buf.push(k);go(i+1,total+k);buf.pop();}
 }
 go(0,0);return out;
}
// Second, different oracle enumerates all unrestricted per-class occupancy
// vectors. It does not use packing, greedy, or reducing to one partial.
function unrestrictedOccupationOracle(caps,g){
 const states=caps.map(A=>allAssignments(A,g)),dims=caps.map(A=>A*g+1);
 const len=dims.reduce((x,y)=>x*y,1),P=caps.reduce((x,y)=>x*y,1),total=g*P,best=new Uint32Array(len);
 let tuples=0;
 if(caps.length===3){
   const [A,B,C]=caps;
   for(const X of states[0])for(const Y of states[1]){
     const partial=X.a.map((x,i)=>(A-x)*(B-Y.a[i])), prefix=(X.total*dims[1]+Y.total)*dims[2];
     for(const Z of states[2]){
       let left=0;for(let i=0;i<g;i++)left+=partial[i]*(C-Z.a[i]);
       const score=total-left,k=prefix+Z.total;if(score>best[k])best[k]=score;tuples++;
     }
   }
 }else{
   function go(depth,key,remain){
     if(depth===caps.length){let u=0;for(const p of remain)u+=p;const w=total-u;if(w>best[key])best[key]=w;tuples++;return;}
     for(const v of states[depth])go(depth+1,key*dims[depth]+v.total,remain.map((x,i)=>x*(caps[depth]-v.a[i])));
   }
   go(0,0,Array(g).fill(1));
 }
 return {dims,best,tuples,total};
}
function independentThreeValue(ds,k){
 const a=ds.map(BigInt),g=a.reduce(gcd),[A,B,C]=a.map(x=>x/g),[x,y,z]=k.map(BigInt);
 const F=x/A+y/B+z/C,P=A*B*C,m=g-F,[r,s,t]=[x%A,y%B,z%C];let v;
 if(m<=0n)v=g*P;
 else if(m===1n)v=g*P-(A-r)*(B-s)*(C-t);
 else {
   v=F*P+r*B*C+s*A*C+t*A*B;
   if(m===2n)v-=min(min(r*s*C,r*t*B),s*t*A);
 }
 return v;
}

test('three exact degrees of freedom, and constructive witnesses',()=>{
 const fixtures=[
  {d:[4,6,10],k:[3,2,4],answer:59n}, // one leftover class
  {d:[4,6,10],k:[1,2,3],answer:44n}, // two, with least pair penalty
  {d:[6,9,15],k:[1,2,3],answer:53n}, // three, all partials separate
  {d:[4,6,10],k:[3,3,0],answer:60n}, // enough full class slots
  {d:[4,6,10],k:[4,5,10],answer:60n}, // cyclic full allocation wraps
 ];
 for(const a of fixtures){
   const x=maxCommonGcdCoverage(a.d,a.k);
   assert.equal(x.covered,a.answer);verifyWitness(Number(x.M),x,expandWitness(x));
 }
});

test('repetition and exact counts; one normalized capacity may be 1',()=>{
 const a=maxCommonGcdCoverage([2,4,6],[1,0,0]);assert.equal(a.covered,6n);
 verifyWitness(12,a,expandWitness(a));
 const x=maxCommonGcdCoverage([2,4,6],[7,1,10],{mode:'exact',distinct:false,period:120n});
 assert.equal(x.covered,120n);verifyWitness(12,x,expandWitness(x));
 assert.throws(()=>maxCommonGcdCoverage([2,4,6],[7,1,10],{mode:'exact'}),RangeError);
 const y=maxCommonGcdCoverage([2,4,6],[2,0,1],{mode:'exact',period:120n});
 verifyWitness(12,y,expandWitness(y));
});

test('large compact solution, expansion is bounded rather than scanning classes',()=>{
 const g=1n<<512n;
 const large=maxCommonGcdCoverage([2n*g,3n*g,5n*g],[2n*g-1n,1n,1n]);
 assert.equal(large.covered,30n*g-8n);
 assert.throws(()=>expandWitness(large,100n),RangeError);
 const small=maxCommonGcdCoverage([2n*g,3n*g,5n*g],[1n,1n,1n]);
 assert.equal(small.covered,31n);assert.equal(expandWitness(small,3n).length,3);
 assert.equal(small.compact[2].partialGcdClass,2n);
});

test('malformed models, limits, and forged witness validation',()=>{
 assert.throws(()=>maxCommonGcdCoverage([6,10,12],[1,2,3]),RangeError);
 assert.throws(()=>maxCommonGcdCoverage([4,4,6],[1,1,1]),RangeError);
 assert.throws(()=>maxCommonGcdCoverage([4,6,10],[1,1,1],{period:58n}),RangeError);
 assert.throws(()=>maxCommonGcdCoverage([4,6,10,14],[1,1,1,1],{maxPartitionWork:1n}),RangeError);
 const s=maxCommonGcdCoverage([4,6,10],[2,1,1]);
 const p=s.compact.map(x=>({...x}));
 p[0].fullClassCount=1n<<140n;
 assert.throws(()=>expandWitness({...s,compact:p},100n),RangeError);
});

test('independent literal oracle verifies all quota triples in five families',()=>{
 for(const ds of [[2,3,5],[3,4,5],[2,4,6],[3,6,9],[4,6,10]]){
   const z=maxCommonGcdCoverage(ds,[0,0,0]),L=Number(z.M),oracle=literalTripleOracle(ds,L);
   for(let a=0;a<=ds[0];a++)for(let b=0;b<=ds[1];b++)for(let c=0;c<=ds[2];c++){
     const q=[a,b,c],x=maxCommonGcdCoverage(ds,q);
     assert.equal(x.covered,BigInt(oracle.best[oracle.idx(a,b,c)]));
     assert.equal(x.covered,independentThreeValue(ds,q));
     verifyWitness(L,x,expandWitness(x));
   }
 }
});

test('exhaustive occupancy oracle bypasses all packing assumptions',()=>{
 for(const {cap,g} of [{cap:[2,3,5],g:3},{cap:[2,3,5,7],g:2}]){
   const ds=cap.map(x=>g*x),r=unrestrictedOccupationOracle(cap,g);
   for(let j=0;j<r.best.length;j++){
     let z=j;const q=Array(ds.length);
     for(let i=q.length-1;i>=0;i--){q[i]=z%r.dims[i];z=Math.floor(z/r.dims[i]);}
     const f=maxCommonGcdCoverage(ds,q);
     assert.equal(f.covered,BigInt(r.best[j]));
     if(j%41===0)verifyWitness(r.total,f,expandWitness(f));
   }
 }
});

test('general exact partition matches independent placements of all partials',()=>{
 let seed=0xf0b2179c;const rng=()=> (seed=(Math.imul(seed,1664525)+1013904223)>>>0);
 for(const caps of [[2,3,5,7],[2,3,5,7,11]])for(let i=0;i<72;i++){
   const g=1+(rng()>>>28)%4, d=caps.map(x=>x*g), k=caps.map(x=>(rng()>>>24)%x), L=g*caps.reduce((x,y)=>x*y,1);
   const x=maxCommonGcdCoverage(d,k), rows=Array.from({length:g},()=>caps.slice());
   let best=0;
   function visit(i){
    if(i===caps.length){
      let u=0;for(const a of rows)u+=a.reduce((x,y)=>x*y,1);
      if(L-u>best)best=L-u;
      return;
    }
    for(const row of rows){row[i]-=k[i];visit(i+1);row[i]+=k[i];}
   }
   visit(0);assert.equal(x.covered,BigInt(best));
   if(i%9===0)verifyWitness(L,x,expandWitness(x));
 }
});
