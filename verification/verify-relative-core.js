console.log(JSON.stringify((()=>{
function core(k,cap=100000){
const V=[],W=[],E=[]; let changed=0,max=0,run=0;
const v=()=>{const i=V.length;V.push(i);W.push(0);changed++;return i};
function root(a){if(V[a]===a)return a;const b=V[a],r=root(b);W[a]+=W[b];V[a]=r;return r;}
function norm([a,i]){const b=root(a);return [b,i+W[a]];}
function merge(a,b){a=norm(a);b=norm(b);if(a[0]===b[0]){if(a[1]!==b[1])throw Error("T-power "+JSON.stringify([a,b,V.length,E.length]));return false;}
if(a[0]>b[0])[a,b]=[b,a];V[b[0]]=a[0];W[b[0]]=a[1]-b[1];changed++;return true;}
const init=v();
const key=(s,i)=>s+":"+i;
let D=[];
function consolidate(){for(;;){D=V.map(()=>new Map);let restart=false;
for(let q=0;q<E.length;q++){const [A,B]=E[q].map(norm);for(let s of [0,1]){const [a,b]=s===0?[A,B]:[B,A];const m=D[a[0]], idx=key(s,a[1]),old=m.get(idx);if(old){if(merge(old,b)){restart=true;break;}}else m.set(idx,b);}if(restart)break;}
if(!restart)break;}}
function get(a,s){const [i,j]=norm(a);return D[i].get(key(s,j));}
function edge(a,b){const x=get(a,0),y=get(b,1);if(x){const z=merge(x,b);if(z)consolidate();return;}if(y){const z=merge(y,a);if(z)consolidate();return;}E.push([a,b]);changed++;consolidate();}
function step(a,s){const b=get(a,s);if(b)return b;const n=[v(),0];consolidate();if(s===0)edge(a,n);else edge(n,a);return n;}
const t=(a,d)=>[a[0],a[1]+d];
const slot=(words)=>{let a=[init,0];for(const x of words){if(typeof x==="number")a=t(a,x);else a=step(a,x==="f"?0:1);}return a;};
consolidate();
for(const word of [["f",k,"f",-k*(k+2),"F"],...Array.from({length:k},(_,j)=>["f",(j+2)*k,"f",-j])]){merge([init,0],slot(word));consolidate();}
const term=Array.from({length:k+1},(_,j)=>[slot(["f",(j+1)*k]),slot(["f",(j+1)*k,"f"])]).flat();
const counts=()=>{let verts=0,edges=0,tri=0,g=0;for(let x=0;x<D.length;x++)if(root(x)===x){verts++;g+=D[x].size;for(const a of D[x].keys()){const [s,i]=a.split(":").map(Number);if(s===0){edges++;if(D[x].has(key(0,i+1)))tri++;}}}return {verts,edges,tri,g,object:V.length,raw:E.length,run};};
const neigh=(s,i)=>[[s,i+(s===0?1:k)],[s,i-(s===0?1:k)],[1-s,i]];
const trace=[];
for(let loop=0;loop<40&&E.length<cap;loop++){
run++;const was=changed;let snapshots=[];for(let x=0;x<D.length;x++)if(root(x)===x)for(const a of D[x].keys()){const [s,i]=a.split(":").map(Number);snapshots.push([[x,i],s]);}
for(const [A,s]of snapshots){const a=norm(A),[x,i]=a;const b=get(a,s);if(!b)throw Error("germ lost");
for(const [s1,i1]of neigh(s,i)){
const c=get([x,i1],s1);
if(c){
 if(s===0&&s1===0&&i1===i+1)edge(b,t(c,k));
 else if(s===0&&s1===0&&i1===i-1)edge(c,t(b,k));
 else if(s===0&&s1===1)edge(t(c,1),t(b,-k));
 else if(s===1&&s1===0)edge(t(b,1),t(c,-k));
 else if(s===1&&s1===1&&i1===i+k)edge(t(b,-1),c);
 else if(s===1&&s1===1&&i1===i-k)edge(t(c,-1),b);
 }else if(neigh(s1,i1).some(([s2,i2])=>(s2!==s||i2!==i)&&get([x,i2],s2)))step([x,i1],s1);
}
if(E.length>=cap)break;
}
trace.push(counts());
if(changed===was) return {closed:true,trace,terminals:term.map(norm),graph:D.map((m,i)=>root(i)===i?[i,[...m]]:null).filter(Boolean)};
}
return {closed:false,trace,terminals:term.map(norm)};
}
return Object.fromEntries([3,4].map(k=>{try{return [k,core(k,2100)];}catch(e){return [k,{error:e.message}];}}));
})(),null,2));
