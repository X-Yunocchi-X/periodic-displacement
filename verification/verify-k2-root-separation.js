"use strict";
// Fixed old z3A geometry, one collar only; no parameter or period search.
const r=(()=>{

const w=[0,0,3,3,2,3]; // f,t,F,T
const gd=i=>(i+2)%4;
const gp=[...w].map((c,j)=>[gd(w[(j+5)%6]),c]);
const labs={f:0,t:1,F:2,T:3};
function solve(words,cap){ let layer=0;const layerCounts=[];
 const H=[],D=[],E=[];let changes=0, rounds=0, folds=0;
 const mk=k=>{const i=H.length;H.push(i);D.push(k===0?Array(10).fill(-1):Array(6).fill(-1));E.push(k);changes++;return i;};
 const find=i=>{while(H[i]!==i){H[i]=H[H[i]];i=H[i];}return i;};
 function eq(x,y){x=find(x);y=find(y);if(x===y)return x;if(E[x]!==E[y])throw Error("kind");if(x>y)[x,y]=[y,x];
  H[y]=x;changes++;folds++;
  for(let j=0;j<D[y].length;j++)if(D[y][j]>=0)put(x,j,D[y][j]);return find(x);}
 function put(x,j,z){x=find(x);z=find(z);if(D[x][j]===-1){D[x][j]=z;changes++;}else eq(D[x][j],z);}
 function get(x,j){const z=D[find(x)][j];return z<0?-1:find(z);}
 function edge(a,g,b){put(a,g,b);put(b,gd(g),a);}
 function sp(c,j,a){put(c,j,a);put(a,4+j,c);}
 const b=mk(0);
 for(const word of words){let x=b;
  for(const ch of [...word].reverse()){const g=labs[ch];let y=get(x,g);if(y<0){y=mk(0);edge(x,g,y);}x=y;}eq(b,x);
 }
 const counts=()=>{let v=0,z=0,e=0,sp=0,tr=0;for(let i=0;i<H.length;i++)if(find(i)===i){
   let L=D[i];if(E[i]===0){v++;e+=L.slice(0,2).filter(x=>x>=0).length;}else{z++;sp+=L.filter(x=>x>=0).length;for(let j=0;j<6;j++)if(L[j]!==-1&&L[(j+1)%6]!==-1)tr++;}
 }return {v,z,e,sp,tr,chi:v+z-e-sp+tr,nodes:H.length,rounds,folds};}
 const trace=[];
 while(H.length<cap){const old=changes;rounds++;
  const len=H.length;for(let x=0;x<len;x++){if(find(x)!==x)continue;
   if(E[x]===0){
    for(let g=0;g<4;g++){const js=gp.map((pair,j)=>pair.includes(g)&&get(x,j+4)>=0?j:-1).filter(j=>j>=0);
     if(js.length>=2&&get(x,g)<0){const probs=js.map(j=>get(get(x,j+4),gp[j][0]===g?(j+5)%6:(j+1)%6)).filter(a=>a>=0);edge(x,g,probs.length?probs[0]:mk(0));}
    }
    for(let j=0;j<6;j++){const [g,h]=gp[j],a=get(x,g),b=get(x,h);
     let z=get(x,j+4);if(z<0&&a>=0&&b>=0){z=mk(1);sp(z,j,x);}
     if(z>=0){if(a>=0)sp(z,(j+5)%6,a);if(b>=0)sp(z,(j+1)%6,b);}
    }
   }else{
    for(let j=0;j<6;j++){
      const k=(j+1)%6,l=(j+2)%6,a=get(x,j),b=get(x,k),c=get(x,l);
      if(a>=0&&b>=0)edge(a,w[j],b);
      if(a>=0&&c>=0&&b<0){
       let d=get(a,w[j]);if(d<0){d=get(c,gd(w[k]));if(d<0)d=mk(0);}
       sp(x,k,d);edge(a,w[j],d);edge(d,w[k],c);
      }
    }
   }
  }
  if(rounds<15||rounds%10===0)trace.push(counts());
  
  if(changes===old){
   const link0=Array.from({length:10},(_,i)=>Array.from({length:10},(_,j)=>i<4&&j>=4?gp[j-4].includes(i):j<4&&i>=4?gp[i-4].includes(j):false));
   const link1=Array.from({length:6},(_,i)=>Array.from({length:6},(_,j)=>(i+1)%6===j||(j+1)%6===i));
   for(let x=0;x<H.length;x++)if(find(x)===x){
    const lk=E[x]===0?link0:link1;
    for(let i=0;i<lk.length;i++){let a=get(x,i);if(a<0)continue;
     if(E[x]===0){
      if(i<4){if(get(a,gd(i))!==x)throw Error("generator reciprocity");}
      else if(get(a,i-4)!==x)throw Error("spoke reciprocity");
     }else if(get(a,i+4)!==x)throw Error("center reciprocity");
     for(let j=i+1;j<lk.length;j++){let b=get(x,j);if(b<0)continue;
      if(lk[i][j]){
       if(E[x]===0){const g=i,corner=j-4,targ=(gp[corner][0]===g?(corner+5)%6:(corner+1)%6);if(get(b,targ)!==a)throw Error("missing full link triangle at vertex");}
       else if((i+1)%6===j?get(a,w[i])!==b:get(b,w[j])!==a)throw Error("missing full link triangle at center");
      }
      else for(let k=0;k<lk.length;k++)if(lk[i][k]&&lk[k][j]&&get(x,k)<0)throw Error("not 3-convex");
     }
    }
   }
   function ep(word){let x=find(b);for(const k of [...word].reverse()){x=get(x,labs[k]);if(x<0)return -1;}return x;}
   const portMap={"FTTTTTTft":["t","ttf","ttttf"],"FTTTTTTTTfttf":["ttf","ttttf","ttttttf"]}; const terminal=(portMap[words[0]]??[]).flatMap(u=>[ep(u),ep("f"+u)]);
   
   layerCounts.push(counts());
   if(layer<1){
    layer++;
    const oldLive=[];for(let x=0;x<H.length;x++)if(find(x)===x)oldLive.push(x);
    for(const r of oldLive){const x=find(r);if(E[x]===0){
      for(let j=0;j<4;j++)if(get(x,j)<0)edge(x,j,mk(0));
      for(let j=0;j<6;j++)if(get(x,4+j)<0)sp(mk(1),j,x);
    }else for(let j=0;j<6;j++)if(get(x,j)<0)sp(x,j,mk(0));
    }
    continue;
   }
   const states=new Int32Array(H.length);let index=0;
   const cycles=[];
   for(let x=0;x<H.length;x++)if(find(x)===x&&E[x]===0&&states[x]===0){
    index++;let path=[],z=x;while(z!==-1&&states[z]===0){states[z]=index;path.push(z);z=get(z,1);}
    if(z!==-1&&states[z]===index)cycles.push(path.slice(path.indexOf(z)));
   }
   const O=find(b),D0=ep("f"),paths={};
for(const [name,start,target] of [["positive",O,D0],["negative",D0,O]]){
 let x=start,n=0,seen=new Set;
 while(x!==-1&&!seen.has(x)){
  if(x===target)break;
  seen.add(x);x=get(x,1);n++;
 }
 paths[name]={found:x===target,walked:n,stopped:x};
}
return {closed:true,layerCounts,terminal,cycles,O,D0,paths};

  }
 }
 return {closed:false,trace,...counts()};
}
return solve(["FTTTTTTTTfttf","fttttf","Tfttttttf"],500000);
})();
if (!r.closed || r.layerCounts.at(-1).v!==114 || r.layerCounts.at(-1).z!==106 || r.paths.positive.found || r.paths.negative.found || r.paths.positive.walked!==5 || r.paths.negative.walked!==11) throw Error('radius-one mismatch: '+JSON.stringify(r));
console.log(JSON.stringify(r,null,2));
