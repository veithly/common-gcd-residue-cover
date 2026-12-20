"use strict";

function nat(x,name,min=0n){
 const r=typeof x==="bigint"?x:Number.isSafeInteger(x)?BigInt(x):-1n;
 if(r<min)throw new RangeError(name+" must be an exact integer >= "+min);
 return r;
}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function min(a,b){return a<b?a:b;}
function normalized(moduli,budgets,options){
 if(!Array.isArray(moduli)||!Array.isArray(budgets)||moduli.length<2||moduli.length!==budgets.length)
   throw new TypeError("need matching arrays of at least two distinct moduli and budgets");
 if(!options||typeof options!=="object"||Array.isArray(options))throw new TypeError("options must be an object");
 const d=moduli.map(x=>nat(x,"modulus",1n)), ask=budgets.map(x=>nat(x,"phase budget"));
 if(new Set(d).size!==d.length)throw new RangeError("merge equal moduli into one phase family");
 const g=d.reduce(gcd), cap=d.map(x=>x/g);
 for(let i=0;i<cap.length;i++)for(let j=0;j<i;j++)if(gcd(cap[i],cap[j])!==1n)
   throw new RangeError("normalized moduli must be pairwise coprime");
 const mode=options.mode??"atMost", distinct=options.distinct??true;
 if(!["atMost","exact"].includes(mode)||typeof distinct!=="boolean")throw new RangeError("invalid mode or distinct flag");
 if(mode==="exact"&&distinct&&ask.some((x,i)=>x>d[i]))throw new RangeError("exact distinct budget exceeds the modulus");
 const k=ask.map((x,i)=>min(x,d[i])), full=k.map((x,i)=>x/cap[i]), rem=k.map((x,i)=>x%cap[i]);
 const P=cap.reduce((x,y)=>x*y,1n), M=g*P, period=nat(options.period??M,"period",1n);
 if(period%M)throw new RangeError("period must be a positive multiple of the least period");
 return {d,ask,g,cap,mode,distinct,k,full,rem,P,M,period,F:full.reduce((x,y)=>x+y,0n)};
}
function uncoveredBlock(S,cap,rem,P){
 let w=P;for(const i of S)w=w/cap[i]*(cap[i]-rem[i]);return w;
}
function orderedCostPartition(pos,groups,cap,rem,P,options){
 const n=pos.length, workLimit=nat(options.maxPartitionWork??5000000n,"maxPartitionWork",1n);
 if(n>22||BigInt(groups)*3n**BigInt(n)>workLimit)
   throw new RangeError("exact partial set partition exceeds work limit");
 const N=1<<n, values=Array(N).fill(0n),count=new Uint8Array(N);
 values[0]=P;
 for(let s=1;s<N;s++){
   const bit=s&-s,i=pos[31-Math.clz32(bit)],rest=s^bit;
   count[s]=count[rest]+1;values[s]=values[rest]/cap[i]*(cap[i]-rem[i]);
 }
 const table=Array.from({length:groups+1},()=>new Map()), pick=Array.from({length:groups+1},()=>new Map());
 function f(g,S){
  if(g===1)return values[S];
  if(table[g].has(S))return table[g].get(S);
  let best=null,take=0;const low=S&-S,rest=S^low;
  for(let u=rest;;u=(u-1)&rest){
   const T=u|low,R=S^T;
   if(count[R]>=g-1){
    const x=values[T]+f(g-1,R);
    if(best===null||x<best){best=x;take=T;}
   }
   if(!u)break;
  }
  if(best===null)throw Error("partial DP invariant");
  table[g].set(S,best);pick[g].set(S,take);return best;
 }
 let S=N-1,g=groups;
 const cost=f(g,S), parts=[];
 while(g){
   const x=g===1?S:pick[g].get(S), out=[];
   for(let i=0;i<n;i++)if(x>>i&1)out.push(pos[i]);
   parts.push(out);S^=x;g--;
 }
 return {cost,parts};
}

function maxCommonGcdCoverage(moduli,budgets,options={}){
 const s=normalized(moduli,budgets,options),{g,cap,full,rem,P,M,F}=s;
 const compact=[],pos=rem.flatMap((r,i)=>r?[i]:[]);
 let partialGroups=[],uncoveredInLeastPeriod=0n,prefix=0n;
 if(F<g){
   const free=g-F, needed=Number(min(free,BigInt(pos.length)));
   if(needed===pos.length)partialGroups=pos.map(i=>[i]);
   else if(needed===1)partialGroups=[pos.slice()];
   else if(pos.length===3&&needed===2){
    let best=null;
    for(const [a,b,c] of [[0,1,2],[0,2,1],[1,2,0]]){
      const i=pos[a],j=pos[b],u=pos[c], loss=rem[i]*rem[j]*(P/(cap[i]*cap[j]));
      if(best===null||loss<best){best=loss;partialGroups=[[i,j],[u]];}
    }
   }else partialGroups=orderedCostPartition(pos,needed,cap,rem,P,options).parts;
   uncoveredInLeastPeriod=(free-BigInt(needed))*P;
   for(const S of partialGroups)uncoveredInLeastPeriod+=uncoveredBlock(S,cap,rem,P);
 }
 const partId=new Map();for(let j=0;j<partialGroups.length;j++)for(const i of partialGroups[j])partId.set(i,F+BigInt(j));
 for(let i=0;i<cap.length;i++){
   const start=prefix%g, partial=rem[i]?(F>=g?(start+full[i])%g:partId.get(i)):null;
   if(rem[i]&&partial===undefined)throw Error("partial group absent");
   compact.push({modulus:s.d[i],phasesPerGcdClass:cap[i],fullClassStart:start,fullClassCount:full[i],partialGcdClass:partial,partialPhaseCount:rem[i]});
   prefix+=full[i];
 }
 const coveredInLeastPeriod=M-uncoveredInLeastPeriod;
 return {...s,compact,partialGroups,coveredInLeastPeriod,uncoveredInLeastPeriod,covered:coveredInLeastPeriod*(s.period/M)};
}
/**
 * Expand the compact gcd-class runs into [modulus, residue] BigInt pairs.
 * The default 100,000-pair guard is independent of the uniform proof.
 */
function expandWitness(solution,maxOutput=100000n){
 if(!solution||typeof solution!=="object")throw new TypeError("a compact solution is required");
 const x=normalized(solution.d,solution.ask,{mode:solution.mode,distinct:solution.distinct,period:solution.period});
 const {compact}=solution,{g,mode,ask,k,cap,d,full,rem}=x;
 const n=(mode==="exact"?ask:k).reduce((u,v)=>u+v,0n);
 if(n>nat(maxOutput,"maxOutput",1n)||n>=4294967296n)throw new RangeError("expanded phases exceed output limit");
 if(!Array.isArray(compact)||compact.length!==d.length)throw new RangeError("invalid compact plan");
 const out=[];
 for(let i=0;i<compact.length;i++){
   const x=compact[i],m=d[i];
   if(!x||x.modulus!==m||x.phasesPerGcdClass!==cap[i]||x.fullClassCount!==full[i]||
      x.partialPhaseCount!==rem[i]||typeof x.fullClassStart!=="bigint"||
      x.fullClassStart<0n||x.fullClassStart>=g)throw new RangeError("invalid compact plan");
   if(x.partialPhaseCount){
     const p=x.partialGcdClass;
     if(typeof p!=="bigint"||p<0n||p>=g||(p+g-x.fullClassStart)%g<full[i])
       throw new RangeError("invalid partial gcd class");
   }else if(x.partialGcdClass!==null)throw new RangeError("invalid zero remainder");
   const emit=(group,z)=>{for(let w=0n;w<z;w++)out.push([m,group+g*w]);};
   for(let j=0n;j<x.fullClassCount;j++)emit((x.fullClassStart+j)%g,x.phasesPerGcdClass);
   if(x.partialPhaseCount)emit(x.partialGcdClass,x.partialPhaseCount);
   if(mode==="exact")for(let j=k[i];j<ask[i];j++)out.push([m,0n]);
 }
 return out;
}

module.exports={maxCommonGcdCoverage,expandWitness};
