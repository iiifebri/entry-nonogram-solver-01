// makefun anchor 3ae53a5af62df3ae55f3f734c14fc6cac2351d89 round 34469972
import{mkdirSync,readdirSync,readFileSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output';
const WG=1340000,RS=5000,PBR=100000,PBN=8000,PG=2000,NP=400,NPR=20;
let G=0;
const ps=[];
for(const id of readdirSync(I).sort()){
  const t=readFileSync(join(I,id,'puzzle.txt'),'utf8').split('\n');
  const h=t[0].trim().split(/\s+/),W=+h[0],H=+h[1];
  const rows=[],cols=[];
  for(let r=0;r<H;r++){const s=t[1+r].trim();rows.push(s===''||s==='0'?[]:s.split(/\s+/).map(Number));}
  for(let c=0;c<W;c++){const s=t[1+H+c].trim();cols.push(s===''||s==='0'?[]:s.split(/\s+/).map(Number));}
  ps.push({id,W,H,rows,cols});
  mkdirSync(join(O,id),{recursive:true});
  writeFileSync(join(O,id,'solution.txt'),Array.from({length:H},()=>'.'.repeat(W)).join('\n')+'\n');
}
ps.sort((a,b)=>a.W*a.H-b.W*b.H||(a.id<b.id?-1:1));
for(let pi=0;pi<ps.length;pi++){
  try{
    const p=ps[pi],mx=Math.max(p.W,p.H);
    const cap=mx<=30?10000:mx<=50?150000:250000;
    const bud=Math.min(cap,WG-G-RS*(ps.length-pi-1));
    if(bud>0)writeGrid(p,solve(p,bud));
  }catch(e){}
}
function writeGrid(p,g){
  const ls=[];
  for(let r=0;r<p.H;r++){let s='';for(let c=0;c<p.W;c++)s+=g[r*p.W+c]===1?'#':'.';ls.push(s);}
  writeFileSync(join(O,p.id,'solution.txt'),ls.join('\n')+'\n');
}
function solve(p,bud){
  const{W,H,rows,cols}=p,L=Math.max(W,H);
  let mk=0;
  for(const c of rows)mk=Math.max(mk,c.length);
  for(const c of cols)mk=Math.max(mk,c.length);
  const S=L+1;
  const fw=new Float64Array((mk+1)*S),bw=new Float64Array((mk+1)*S);
  const lv=new Int8Array(L),dv=new Int8Array(L),df=new Float64Array(L+1),ep=new Int16Array(L+1),fc=new Float64Array(L),ec=new Float64Array(L);
  const B={w:0,lim:bud};
  const g=new Int8Array(W*H);
  const st0={W,H,rows,cols,g,tr:[],unk:W*H,dR:new Uint8Array(H).fill(1),dC:new Uint8Array(W).fill(1),rU:new Int16Array(H).fill(W),cU:new Int16Array(W).fill(H)};
  let best=g.slice(),bestUnk=W*H;
  const snap=()=>{if(st0.unk<bestUnk){bestUnk=st0.unk;best=g.slice();}};
  function dp(clue,vals,n){
    const k=clue.length,s=n+1;
    ep[0]=0;
    for(let i=0;i<n;i++)ep[i+1]=ep[i]+(vals[i]===2?1:0);
    fw[0]=1;
    for(let i=1;i<=n;i++)fw[i]=vals[i-1]!==1?fw[i-1]:0;
    for(let q=1;q<=k;q++){
      fw[q*s]=0;
      const b=clue[q-1];
      for(let i=1;i<=n;i++){
        let v=vals[i-1]!==1?fw[q*s+i-1]:0;
        if(i>=b){
          const st=i-b;
          if(ep[i]-ep[st]===0){
            if(st===0){if(q===1)v+=1;}
            else if(vals[st-1]!==1)v+=fw[(q-1)*s+st-1];
          }
        }
        fw[q*s+i]=v;
      }
    }
    bw[k*s+n]=1;
    for(let i=n-1;i>=0;i--)bw[k*s+i]=vals[i]!==1?bw[k*s+i+1]:0;
    for(let q=k-1;q>=0;q--){
      bw[q*s+n]=0;
      const b=clue[q];
      for(let i=n-1;i>=0;i--){
        let v=vals[i]!==1?bw[q*s+i+1]:0;
        const e=i+b;
        if(e<=n&&ep[e]-ep[i]===0){
          if(e===n){if(q===k-1)v+=1;}
          else if(vals[e]!==1)v+=bw[(q+1)*s+e+1];
        }
        bw[q*s+i]=v;
      }
    }
    if(fw[k*s+n]===0)return 0;
    for(let i=0;i<=n;i++)df[i]=0;
    for(let q=0;q<k;q++){
      const b=clue[q];
      for(let st=0;st+b<=n;st++){
        const e=st+b;
        if(ep[e]-ep[st]!==0)continue;
        if(st>0&&vals[st-1]===1)continue;
        if(e<n&&vals[e]===1)continue;
        const pre=st>0?st-1:0,post=e<n?e+1:n;
        const c=fw[q*s+pre]*bw[(q+1)*s+post];
        if(c>0){df[st]+=c;df[e]-=c;}
      }
    }
    let run=0;
    for(let i=0;i<n;i++){
      run+=df[i];fc[i]=run;
      let em=0;
      if(vals[i]!==1)for(let q=0;q<=k;q++)em+=fw[q*s+i]*bw[q*s+i+1];
      ec[i]=em;
      const f=fc[i]>0,e2=ec[i]>0;
      if(!f&&!e2)return 0;
      dv[i]=f&&!e2?1:(!f&&e2?2:0);
    }
    return 1;
  }
  function setCell(T,i,v,s){
    if(T.g[i]!==0)return;
    T.g[i]=v;T.tr.push(i);T.unk--;
    const r=(i/W)|0,c=i%W;
    T.rU[r]--;T.cU[c]--;
    if(s!==1)T.dR[r]=1;
    if(s!==2)T.dC[c]=1;
  }
  function undoTo(T,m){
    for(let j=T.tr.length-1;j>=m;j--){
      const i=T.tr[j];
      T.g[i]=0;T.unk++;
      const r=(i/W)|0,c=i%W;
      T.rU[r]++;T.cU[c]++;T.dR[r]=1;T.dC[c]=1;
    }
    T.tr.length=m;
  }
  function lineR(T,r){
    for(let j=0;j<W;j++)lv[j]=T.g[r*W+j];
    B.w++;
    if(!dp(T.rows[r],lv,W))return false;
    for(let j=0;j<W;j++)if(dv[j])setCell(T,r*W+j,dv[j],1);
    return true;
  }
  function lineC(T,c){
    for(let j=0;j<H;j++)lv[j]=T.g[j*W+c];
    B.w++;
    if(!dp(T.cols[c],lv,H))return false;
    for(let j=0;j<H;j++)if(dv[j])setCell(T,j*W+c,dv[j],2);
    return true;
  }
  function prop(T,lim){
    for(;;){
      let moved=false;
      for(let r=0;r<H;r++)if(T.dR[r]){T.dR[r]=0;if(B.w>=lim)return 2;const m=T.tr.length;if(!lineR(T,r))return 1;if(T.tr.length>m)moved=true;}
      for(let c=0;c<W;c++)if(T.dC[c]){T.dC[c]=0;if(B.w>=lim)return 2;const m=T.tr.length;if(!lineC(T,c))return 1;if(T.tr.length>m)moved=true;}
      if(!moved)return T.unk===0?3:0;
    }
  }
  function verify(){
    for(let r=0;r<H;r++){
      let k=0,bi=0;
      const cl=rows[r];
      for(let c=0;c<=W;c++){
        const f=c<W&&g[r*W+c]===1;
        if(f)k++;
        else if(k>0){if(bi>=cl.length||cl[bi]!==k)return false;bi++;k=0;}
      }
      if(bi!==cl.length)return false;
    }
    for(let c=0;c<W;c++){
      let k=0,bi=0;
      const cl=cols[c];
      for(let r=0;r<=H;r++){
        const f=r<H&&g[r*W+c]===1;
        if(f)k++;
        else if(k>0){if(bi>=cl.length||cl[bi]!==k)return false;bi++;k=0;}
      }
      if(bi!==cl.length)return false;
    }
    return true;
  }
  function trial(i,v,limP){
    const tg=st0.g.slice();tg[i]=v;
    const t={W,H,rows,cols,g:tg,tr:[],unk:st0.unk-1,dR:new Uint8Array(H),dC:new Uint8Array(W),rU:st0.rU.slice(),cU:st0.cU.slice()};
    const r=(i/W)|0,c=i%W;
    t.rU[r]--;t.cU[c]--;t.dR[r]=1;t.dC[c]=1;
    return{s:prop(t,limP),t};
  }
  function probe(limP){
    for(;;){
      let moved=false;
      for(let i=0;i<W*H;i++){
        if(st0.g[i]!==0)continue;
        if(B.w>=limP)return 2;
        const a=trial(i,1,limP);
        if(a.s===3){st0.g.set(a.t.g);st0.unk=0;return 3;}
        if(a.s===2)return 2;
        if(a.s===1){
          setCell(st0,i,2);
          const s=prop(st0,limP);
          if(s===3)return 3;
          if(s===1)return 1;
          if(s===2)return 2;
          moved=true;continue;
        }
        const b=trial(i,2,limP);
        if(b.s===3){st0.g.set(b.t.g);st0.unk=0;return 3;}
        if(b.s===2)return 2;
        if(b.s===1){
          setCell(st0,i,1);
          const s=prop(st0,limP);
          if(s===3)return 3;
          if(s===1)return 1;
          if(s===2)return 2;
          moved=true;continue;
        }
        let ch=false;
        for(const j of a.t.tr)if(a.t.g[j]!==0&&a.t.g[j]===b.t.g[j]&&st0.g[j]===0){setCell(st0,j,a.t.g[j]);ch=true;}
        if(ch){
          const s=prop(st0,limP);
          if(s===3)return 3;
          if(s===1)return 1;
          if(s===2)return 2;
          moved=true;
        }
      }
      if(!moved)return B.w>=limP?2:0;
      if(B.w>=limP)return 2;
    }
  }
  function branch(){
    let bi=-1,bn=1e9,br=true;
    for(let r=0;r<H;r++)if(st0.rU[r]>0&&st0.rU[r]<bn){bn=st0.rU[r];bi=r;br=true;}
    for(let c=0;c<W;c++)if(st0.cU[c]>0&&st0.cU[c]<bn){bn=st0.cU[c];bi=c;br=false;}
    let clue,n;
    if(br){for(let j=0;j<W;j++)lv[j]=st0.g[bi*W+j];clue=rows[bi];n=W;}
    else{for(let j=0;j<H;j++)lv[j]=st0.g[j*W+bi];clue=cols[bi];n=H;}
    B.w++;
    if(!dp(clue,lv,n))return null;
    let bj=-1,bs=-1,bv=1;
    for(let j=0;j<n;j++){
      const idx=br?bi*W+j:j*W+bi;
      if(st0.g[idx]!==0)continue;
      const f=fc[j],e=ec[j],s=f+e,sk=s>0?Math.abs(f-e)/s:0;
      if(sk>bs){bs=sk;bj=j;bv=f>=e?1:2;}
    }
    if(bj<0)return null;
    return{idx:br?bi*W+bj:bj*W+bi,val:bv};
  }
  function backtrack(){
    while(frames.length){
      const f=frames[frames.length-1];
      if(!f.s){
        undoTo(st0,f.m);f.s=true;f.v=f.v===1?2:1;f.m=st0.tr.length;setCell(st0,f.i,f.v);
        return true;
      }
      undoTo(st0,f.m);frames.pop();
    }
    return false;
  }
  const frames=[];
  let st=prop(st0,B.lim);
  if(st===3){G+=B.w;return verify()?g:best;}
  if(st===1||st===2){G+=B.w;return best;}
  snap();
  if(st0.unk<=PG){
    st=probe(Math.min(B.lim,B.w+PBR));
    if(st===3){G+=B.w;return verify()?g:best;}
    if(st===1){G+=B.w;return best;}
    snap();
  }
  let lastProbeUnk=-1;
  for(;;){
    st=prop(st0,B.lim);
    if(st===3){G+=B.w;return verify()?g:best;}
    if(st===1){if(!backtrack()){G+=B.w;return best;}continue;}
    if(st===2){G+=B.w;return best;}
    snap();
    if(st0.unk<=NP&&(lastProbeUnk<0||lastProbeUnk-st0.unk>=NPR)){
      lastProbeUnk=st0.unk;
      st=probe(Math.min(B.lim,B.w+PBN));
      if(st===3){G+=B.w;return verify()?g:best;}
      if(st===1){if(!backtrack()){G+=B.w;return best;}continue;}
      snap();
      continue;
    }
    const b=branch();
    if(!b){if(!backtrack()){G+=B.w;return best;}continue;}
    frames.push({i:b.idx,v:b.val,m:st0.tr.length,s:false});
    setCell(st0,b.idx,b.val);
  }
}
