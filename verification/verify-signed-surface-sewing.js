"use strict";
const D=new Set([1,2,4]), t=[1,0,3,2,5,4], b=[0,2,4,3,1,5], N=24;
const T0=Array.from({length:N},(_,i)=>{
  const s=Math.floor(i/6),j=t[i%6];
  return D.has(j)?6*((s+1)%4)+(s<3?b[j]:j):6*s+j;
});
const T=T0.map((j,i)=>{const s=Math.floor(i/6);return s<3&&t[i%6]===0?6*((s+1)%3):j;});
const B=Array.from({length:N},(_,i)=>6*Math.floor(i/6)+b[i%6]);
const U=[...B],V=Array.from({length:N},(_,i)=>6*Math.floor(i/6)+t[i%6]);
const inv=a=>{let z=[];a.forEach((y,i)=>z[y]=i);if(z.length!==N||new Set(a).size!==N)throw Error('not perm');return z;};
function cycle(a){let used=new Set,out=[];for(let x=0;x<N;x++)if(!used.has(x)){
  let y=x,L=[];do{L.push(y);used.add(y);y=a[y];}while(y!==x);out.push(L);
}return out;}
for(const f of [T0,T]){
 const W=[f,B,inv(f),inv(B),U,V,inv(U),inv(V)];
 for(let i=0;i<N;i++)if(W.reduce((x,p)=>p[x],i)!==i)throw Error('relator');
}
if(T[19]!==18||B[18]!==18||cycle(T).length!==1)throw Error('protected root');
console.log(JSON.stringify({pre:cycle(T0).map(x=>x.length),post:cycle(T),bCycles:cycle(B).map(x=>x.length)},null,2));
