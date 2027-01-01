'use strict';
// All scene times are continuous. The only solid geometry belongs to the traveller.
const $=id=>document.getElementById(id);
const data=JSON.parse($('index').textContent), parts=data.parts, model=data.model;
const PI=Math.PI, TAU=2*PI, deg=PI/180, sin=Math.sin,cos=Math.cos;
const clamp=(x,a=0,b=1)=>Math.max(a,Math.min(b,x)),mix=(a,b,t)=>a+(b-a)*t;
const mod=(x,p)=>x-Math.floor(x/p)*p, short=(x,p)=>mod(x+.5*p,p)-.5*p;
function ramp(a,b,x){const t=clamp((x-a)/(b-a));return t*t*(3-2*t);}
const vadd=(a,b)=>a.map((v,i)=>v+b[i]);
const minus=(a,b)=>a.map((v,i)=>v-b[i]);
const scale=(a,k)=>a.map(v=>v*k);
const norm=a=>scale(a,1/Math.max(1.e-12,Math.hypot(...a)));
const dot=(a,b)=>a[0]*b[0]+a[1]*b[1]+a[2]*b[2];
const cross=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const mat3=(a,b,c)=>new Float32Array([a[0],b[0],c[0],a[1],b[1],c[1],a[2],b[2],c[2]]);
const vectorAt=(a,b,t)=>a.map((x,i)=>mix(x,b[i],t));
const wrappedAngle=(a,b)=>a+short(b-a,TAU);
function randomSeed(n){return ()=>{n=(Math.imul(n,1664525)+1013904223)>>>0;return n/4294967296;};}
function raw(id){
  const text=$(id).textContent, blocks=[];
  if(Uint8Array.fromBase64)return [Uint8Array.fromBase64(text)];
  for(let i=0;i<text.length;i+=196608){
    const p=atob(text.slice(i,i+196608)),b=new Uint8Array(p.length);
    for(let j=0;j<b.length;j++)b[j]=p.charCodeAt(j);
    blocks.push(b);
  }
  return blocks;
}
const STEP=4.21,PACE=STEP/1.5,SPAN=STEP*120,LENGTH=SPAN*6,RADIUS=LENGTH/TAU;
const PLACES=['晴风花坡','云麓牧场','松影湖畔','风车原野','红瓦小镇','杉木山谷'];
const SCENES=data.cliffs;
const CLIMATES=['春','夏','秋','冬'];
const seasonInk=['#b65567','#34745a','#ba5b26','#456998'];
const DEFAULT_YAW=58*deg,DEFAULT_ELEV=-5.65*deg;
const reduced=matchMedia('(prefers-reduced-motion: reduce)').matches;
const centre=[0,.65,14.62];
const views=[
  {name:'全景跟随',tag:'整座城堡',yaw:58,tilt:-5.65,zoom:1,point:centre},
  {name:'赤铜巨口',tag:'正面 · 牙齿与铆钉',yaw:18,tilt:-12,zoom:3.15,point:[0,-9.31,10.82]},
  {name:'红瓦小屋',tag:'侧面 · 屋脊与窗台',yaw:46,tilt:8,zoom:3.6,point:[3.65,-5.7,16.48]},
  {name:'空中花园',tag:'后方 · 露台与花圃',yaw:141,tilt:36,zoom:4.1,point:[2.43,7.77,14.02]},
  {name:'烟囱与旗',tag:'上层 · 桅杆与炉管',yaw:104,tilt:8,zoom:2.32,point:[0,5.8,23.56]},
  {name:'螺旋尾桨',tag:'后方 · 传动机构',yaw:157,tilt:-7,zoom:3.54,point:[0,14.0,8.62]},
  {name:'黄铜足爪',tag:'下方 · 机械关节',yaw:63,tilt:7,zoom:3.23,point:[5.4,-2.96,4.12]},
  {name:'炉膛轮系',tag:'巨口 · 传动齿轮',yaw:8,tilt:-3.9,zoom:10.82,point:[1.43,-9.24,11.37]},
  {name:'露台炉火',tag:'花园 · 拱廊与壁炉',yaw:150,tilt:16.8,zoom:9.23,point:[2.26,5.67,14.66]},
];
class Climate{
  constructor(seed){
    this.rand=randomSeed(seed);this.mode=-1;
    this.current=[0,1,0,0];this.from=this.current.slice();
    this.target=1;this.t=1;this.period=10;this.bank=[];
    this.until=22+this.rand()*12;
  }
  next(){
    if(!this.bank.length){
      const deck=[0,1,2,3];
      for(let n=3;n>0;n--){let j=Math.floor(this.rand()*(n+1));[deck[n],deck[j]]=[deck[j],deck[n]];}
      if(deck[3]===this.target)[deck[0],deck[3]]=[deck[3],deck[0]];
      this.bank=deck;
    }
    return this.bank.pop();
  }
  aim(index,seconds){
    this.from=this.current.slice();this.target=index;this.period=seconds;this.t=0;
    this.until=seconds+25+this.rand()*23;
  }
  set(index,change=true){
    this.mode=index;this.bank=[];
    if(index>=0)this.aim(index,2.45);
    else if(change)this.aim(this.next(),3.45);
  }
  update(dt,delta){
    // Manual season changes can also be inspected with the machine at rest.
    if(this.mode<0){
      this.until-=delta;
      if(this.until<=0)this.aim(this.next(),8.5+this.rand()*4);
    }
    const flow=this.period<5?dt:Math.max(dt,delta);
    this.t=Math.min(1,this.t+flow/this.period);
    const a=ramp(0,1,this.t);
    for(let j=0;j<4;j++)this.current[j]=mix(this.from[j],+(this.target===j),a);
  }
}
class Motion{
  constructor(){
    this.track=new Float32Array(raw('gait')[0].buffer);
    this.pose=new Float32Array(234);this.joint=new Float32Array(16*23);
    this.feet=this.pose.subarray(216,228);this.tips=this.pose.subarray(228);
    this.evaluate(0,0);
  }
  // Exact circular inverse-kinematic samples. Interpolate in the local moving frame.
  evaluate(d,t){
    let f=mod(d*36/STEP,72),i=Math.floor(f),r=f-i;
    const m=this.track,p=this.pose,w=234;
    const a=mod(i-1,72)*w,b=i*w,c=mod(i+1,72)*w,e=mod(i+2,72)*w;
    const x=r*r,y=x*r,wa=-.5*r+x-.5*y,wb=1-2.5*x+1.5*y,wc=.5*r+2*x-1.5*y,we=.5*(y-x);
    for(let j=0;j<w;j++)p[j]=wa*m[a+j]+wb*m[b+j]+wc*m[c+j]+we*m[e+j];
    const J=this.joint;
    for(let n=0;n<18;n++)for(let j=0;j<4;j++){
      const u=n*12+j,v=n*16+j*4;
      J[v]=p[u];J[v+1]=p[u+4];J[v+2]=p[u+8];J[v+3]=+(j===3);
    }
    // These local rotations are also used by the shadow and picking passes.
    for(let i=0;i<model.wheels.length;i++){
      const [center,axis,rate]=model.wheels[i],theta=TAU*(d/(STEP*4)+t*.026)*rate+(i===1?model.pinion:0);
      const [x,y,z]=norm(axis),cs=cos(theta),sn=sin(theta),k=1-cs;
      // Rodrigues' formula in column order.
      const A=[cs+k*x*x,k*x*y+sn*z,k*x*z-sn*y,
        k*x*y-sn*z,cs+k*y*y,k*y*z+sn*x,
        k*x*z+sn*y,k*y*z-sn*x,cs+k*z*z];
      const p=(i+19)*16;
      for(let j=0;j<4;j++){
        let delta=0;
        for(let col=0;col<3;col++){
          const a=col*3,o=p+j+col*4;
          J[o]=J[j]*A[a]+J[j+4]*A[a+1]+J[j+8]*A[a+2];
          delta+=center[col]*(J[j+4*col]-J[o]);
        }
        J[p+j+12]=J[j+12]+delta;
      }
    }
    // Lower lip is a separate rigid assembly, with a real transverse hinge.
    const ang=deg*(1.72+1.3*sin(t*1.49)+.75*sin(TAU*f/36)+5.35*Math.pow(.5+.5*cos(t*.412-2.7),12));
    const m1=cos(ang),m2=sin(ang),q=18*16;
    for(let j=0;j<4;j++){
      J[q+j]=J[j];
      J[q+j+4]=m1*J[j+4]+m2*J[j+8];
      J[q+j+8]=-m2*J[j+4]+m1*J[j+8];
      J[q+j+12]=J[j+12]-7.09*(J[j+4]-J[q+j+4])+9.31*(J[j+8]-J[q+j+8]);
    }
  }
  point(p,k=0){
    if(k<0)return p.slice();
    const j=this.joint,o=16*k;
    return [0,1,2].map(i=>p[0]*j[o+i]+p[1]*j[o+4+i]+p[2]*j[o+8+i]+j[o+12+i]);
  }
  local(p,k){
    const j=this.joint,o=16*k,v=minus(p,this.point([0,0,0],k));
    // Cubic interpolation can make an otherwise rigid sample very slightly
    // non-orthogonal. Use the reciprocal basis when unprojecting a picked point.
    const [a,b,c]=[0,4,8].map(i=>j.subarray(o+i,o+i+3));
    const r=cross(b,c),det=dot(a,r);
    return [r,cross(c,a),cross(a,b)].map(h=>dot(v,h)/det);
  }
}
class Orbit {
  constructor(){
    this.dx=this.dy=0;
    this.heading=this.yaw=DEFAULT_YAW;
    this.alt=this.pitch=DEFAULT_ELEV;
    this.goal=this.zoom=1;this.target=centre.slice();this.pivot=centre.slice();
    this.part=-1;this.view=0;this.spin=false;this.beginFocus();
  }
  beginFocus(){
    this.focusStart=this.pivot.slice();this.focusAge=0;this.locked=false;
  }
  to(which){
    const p=views[which];this.view=which;this.spin=false;
    this.heading=wrappedAngle(this.yaw,p.yaw*deg);
    this.alt=p.tilt*deg;this.goal=p.zoom;this.target=p.point.slice();
    this.part=which===0||which===6?-1:0;this.beginFocus();
  }
  lookAt(hit,pose){
    this.part=hit.bone;this.target=pose.local(hit.point,hit.bone);
    this.goal=clamp(this.goal*1.9,3.12,13);this.spin=false;this.view=-1;this.beginFocus();
  }
  orbit(x,y){
    this.spin=false;
    this.heading+=x;this.alt=clamp(this.alt+y,-1.49,1.548);
    this.view=-1;
  }
  magnify(f){
    this.goal=clamp(this.goal*f,.47,14);
    if(this.goal<1.34&&(this.part!==-1||this.view===6||this.target.some((v,i)=>v!==centre[i]))){
      this.target=centre.slice();this.part=-1;this.view=-1;this.beginFocus();
    }
  }
  frame(dt,pose,ar,fast=false){
    if(this.spin)this.heading+=dt*.127;
    const k=fast||reduced?1:1-Math.exp(-dt*12),q=fast||reduced?1:1-Math.exp(-dt*7.8);
    this.yaw=mix(this.yaw,this.heading,k);this.pitch=mix(this.pitch,this.alt,k);
    const dest=pose.point(this.target,this.part);
    // Blend from the previous pivot into the moving target's *current* pose.
    // Chasing the previous frame forever leaves a lag on moving claws and tips.
    if(!this.locked){
      this.focusAge+=dt;
      if(fast||reduced||this.focusAge>=.61)this.locked=true;
    }
    if(this.locked)this.pivot=dest;
    else{
      const weight=Math.exp(-7.8*this.focusAge)*(1-ramp(.29,.61,this.focusAge));
      this.pivot=vectorAt(dest,this.focusStart,weight);
    }
    this.zoom=Math.exp(mix(Math.log(this.zoom),Math.log(this.goal),q));
    this.compose(ar);
  }
  // Paired screens sample one interpolated camera pose, not two independent
  // smoothing filters. Rebuild the axes and perspective only once per pane.
  compose(ar){
    const h=this.yaw,p=this.pitch;
    this.right=[cos(h),sin(h),0];
    this.look=[-sin(h)*cos(p),cos(h)*cos(p),-sin(p)];
    this.up=cross(this.right,this.look);
    this.axes=mat3(this.right,this.up,this.look);this.ar=ar;
    // The machine, path, shadows and every root use this exact same eye.
    // For a low orbit dolly toward the pivot and open the lens in proportion.
    // This preserves the framing and avoids a sliding artificial horizon.
    const nominal=clamp(95/Math.pow(this.zoom,.789),38,130);
    const softMin=(a,b,w)=>Math.min(a,b)-Math.max(0,w-Math.abs(a-b))**2/(4*w);
    const clearance=Math.max(2.13,this.pivot[2]);
    const limit=(clearance-2.13)/Math.max(.00001,-sin(p));
    const near=Math.min(nominal,Math.max(33.,.407*nominal));
    const above=softMin(nominal,limit,nominal*.071);
    const grade=Math.min(nominal,-softMin(-above,-near,near*.232));
    // The underside is an inspection angle beyond the walkable surface.
    // Recover the regular focal length once the road is out of the shot.
    const height=this.pivot[2]+grade*sin(p);
    const weight=ramp(3.,10.,this.pivot[2])*ramp(-12.,-.36,height);
    this.distance=mix(nominal,grade,weight);
    this.eye=minus(this.pivot,scale(this.look,this.distance));
    // The panoramic lens retains a little more of the travelling castle.
    // Close-up presets still frame their own hinges and windows exactly.
    const panoramaFit=1+.175*ramp(2.24,3.49,ar)*(1.-ramp(1.02,2.25,this.zoom));
    const fit=Math.min(1,ar*1.245)*panoramaFit;
    this.focal=1.717*fit*this.zoom*this.distance/mix(95.,81.35,ramp(1.,2.3,this.zoom));
    this.optics=[this.focal/ar,this.focal,ar,this.zoom];
    if(Math.abs(this.yaw)>TAU*100){
      const v=Math.trunc(this.yaw/TAU)*TAU;this.yaw-=v;this.heading-=v;
    }
  }
  // Sprites can request unshifted coordinates because their vertex shader
  // applies the same offset as solid geometry. Public projection includes it.
  project(p,raw=false){
    const q=minus(p,this.eye),depth=dot(q,this.look),k=this.focal/depth;
    return [.5+(raw?0:this.dx)+dot(q,this.right)*k/this.ar,.5+(raw?0:this.dy)+dot(q,this.up)*k,depth,k];
  }
  ray(u,v){return vadd(this.look,vadd(scale(this.right,(u-.5-this.dx)*this.ar/this.focal),scale(this.up,(v-.5-this.dy)/this.focal)));}
}
const initialSeed=globalThis.crypto?.getRandomValues?.(new Uint32Array(1))[0]??Math.floor(Math.random()*0xffffffff);
class Journey{
  constructor(){
    this.time=0;this.distance=0;this.playing=!reduced;this.rate=1;this.aimAt=null;this.draggingMap=false;this.rounds=0;this.walkedFrom=null;
    this.camera=new Orbit();this.motion=new Motion();this.weather=new Climate(initialSeed);
  }
  get meter(){return mod(this.distance,LENGTH);}
  get leg(){return Math.floor(mod(this.meter/SPAN+.5,6));}
  get circuit(){return this.rounds;}
  travel(dt,ar,fast=false){
    const delta=this.playing&&this.aimAt===null&&!this.draggingMap?dt*this.rate:0;
    this.walkedFrom=delta>0?this.distance:null;
    if(this.aimAt!==null){
      const d=this.aimAt-this.distance;
      const n=Math.abs(d);
      if(n<.022){this.distance=this.aimAt;this.aimAt=null;}
      else{
        const speed=this.draggingMap?Math.min(n*14.,450.):Math.min(n*6.8,95.+Math.sqrt(n)*5.);
        this.distance+=Math.sign(d)*Math.min(n,speed*dt);
      }
    }else{
      const previous=this.meter;
      this.distance+=delta*PACE;
      if(delta>0&&this.meter<previous)this.rounds++;
    }
    this.time+=dt;
    this.weather.update(dt,Math.min(dt*2.4,delta));
    if(this.playing||this.aimAt!==null||this.draggingMap||this.camera.spin)this.hold=null;
    this.motion.evaluate(this.meter,this.hold??this.time);
    this.camera.frame(dt,this.motion,ar,fast);
  }
}
// The same scene serves the single panoramic display, a split browser window,
// a computer and a phone. Only the UI is scaled. The drawing buffer has an
// independent pixel budget, and the world always has a single optical centre.
const panorama=(()=>{
  const p=new URLSearchParams(location.search),hint=p.get('livis')??(window.N5Display.wide?'1':null);
  const prefer=p.get('side'),key='wayfarer/monitor/1';
  const value={mode:'auto',side:'left',pixels:'auto'};
  const valid={mode:['auto','wide','normal'],side:['left','right'],pixels:['auto','fast','native']};
  try{
    const saved=JSON.parse(localStorage.getItem(key));
    if(saved)for(const k in value)if(valid[k].includes(saved[k]))value[k]=saved[k];
  }catch{}
  if(prefer==='left'||prefer==='right')value.side=prefer;
  value.pixels=['fast','auto','native'][N5Display.rank];
  const vehicle=/livis|lixiang|liauto|Li[ _-]?OS\b/i.test(navigator.userAgent);
  const coarse=matchMedia('(any-pointer:coarse)');
  let sawPanorama=false,forced=hint==='1'?'wide':hint==='0'?'normal':'',stamp='';
  const main=document.documentElement;
  const screenMode={
    active:false,wide:false,scale:1,value,
    update(){
      const W=main.clientWidth||innerWidth,H=main.clientHeight||innerHeight,ar=W/H;
      const native=(screen.width||W)/Math.max(1,screen.height||H);
      const sufficient=W>=760&&H>=340&&ar>=1.38;
      const panoramic=ar>=2.59&&W>=992&&H>=395;
      if(panoramic&&coarse.matches)sawPanorama=true;
      const probable=panoramic||vehicle||((native>=2.59&&screen.width>=992||sawPanorama)&&coarse.matches);
      const mode=forced||value.mode;
      const wide=sufficient&&(duet.linked||mode==='wide'||mode==='auto'&&probable);
      const offer=sufficient&&(probable||mode==='wide'||(W>=920&&ar>=1.57));
      // Use a virtual 700px-tall drawing area for the touchscreen controls.
      // Leave room at the sides for gesture regions and at the foot for OS UI.
      const roomy=!wide&&W>=800&&H>=550;
      const factor=wide?Math.min(W/970,Math.max(.81,Math.min(3.2,H/698))):
        roomy?Math.min(W/960,Math.max(1,Math.min(3.4,H/714))):1;
      const stampNow=[wide,offer,W,H,factor,value.side,value.pixels,mode,duet.linked,duet.right].join('|');
      if(stampNow===stamp)return;
      stamp=stampNow;
      this.active=wide;this.wide=panoramic;this.scale=factor;
      main.classList.toggle('panorama',wide);
      main.classList.toggle('roomy',roomy);
      main.classList.toggle('shortPanorama',wide&&H/factor<603);
      main.classList.toggle('canSetScreen',offer);
      main.dataset.hand=duet.linked?(duet.right?'right':'left'):value.side;
      main.style.setProperty('--ui-scale',factor);
      main.style.setProperty('--ui-w',W/factor+'px');main.style.setProperty('--ui-h',H/factor+'px');
      $('swapHand').hidden=!wide||duet.linked;
      const left=main.dataset.hand==='left';
      const title=left?'移到右侧':'移到左侧';
      $('handName').textContent=title;
      $('swapHand').setAttribute('aria-label','将操作区'+title);
      $('swapHand').dataset.tip='将操作区'+title;
      $('fullscreen').hidden=!document.fullscreenEnabled;
      $('monitorPrefs').hidden=!offer&&!duet.linked;
      $('readTips').hidden=!wide;
      if(!wide)$('guide').classList.remove('tips');
      this.tips($('guide').classList.contains('tips'));
      $('densityPrefs').hidden=!wide;
      for(const b of document.querySelectorAll('[data-pref]')){
        const v=b.dataset.pref==='mode'?mode:value[b.dataset.pref];
        b.setAttribute('aria-pressed',String(v===b.dataset.choice));
      }
    },
    change(k,v){
      if(!valid[k]?.includes(v))return;
      if(k==='mode')forced='';
      if(k==='pixels'&&N5Display.rank!==['fast','auto','native'].indexOf(v)){
        N5Display.set({fast:'8155',auto:'balanced',native:'full'}[v]);return;
      }
      value[k]=v;
      try{localStorage.setItem(key,JSON.stringify(value));}catch{}
      this.update();
      if(loaded&&!lost){
        painter.budget=1;painter.frames=0;painter.span=0;painter.resize();
        sim.camera.frame(0,sim.motion,duet.aspect(painter.ar));
        refresh(true);
      }
    },
    tips(show){
      $('guide').classList.toggle('tips',show);
      $('readTips').setAttribute('aria-expanded',String(show));
      $('readTips').textContent=show?'返回设置':'操作说明';
      $('guideTitle').textContent=!this.active?'漫游指南':show?'漫游指南':'屏幕与画质';
      $('guide').scrollTop=0;
    },
    setup(){
      $('readTips').onclick=()=>this.tips(!$('guide').classList.contains('tips'));
      $('swapHand').onclick=()=>{
        this.change('side',value.side==='left'?'right':'left');
        openPanel();logStatus('操作区已移至'+(value.side==='left'?'左侧':'右侧'),1300);
      };
      for(const b of document.querySelectorAll('[data-pref]')){
        b.onclick=()=>{
          this.change(b.dataset.pref,b.dataset.choice);
          if(b.dataset.pref==='mode')openPanel();
        };
      }
      const adjust=()=>{
        this.update();
        if(loaded&&!lost)painter.resize();
      };
      window.addEventListener('resize',adjust,{passive:true});
      window.visualViewport?.addEventListener('resize',adjust,{passive:true});
      this.update();
    },
    report(renderer){
      if(!$('pixelInfo')||!this.active)return;
      const v=renderer.canvas;
      const text='当前绘制 '+v.width+' × '+v.height+'　·　'+(main.dataset.hand==='left'?'左侧操作':'右侧操作');
      if($('pixelInfo').textContent!==text)$('pixelInfo').textContent=text;
    },
    // A high pixel ratio on an Android car display must not place the
    // renderer under the old handset cap of 1570px across the entire view.
    ratio(renderer,box){
      const dpr=window.N5Display.density(),edge=Math.max(box.width,box.height);
      const full=renderer.mesh?.detail==='full';
      if(N5Display.high)return Math.min(dpr,renderer.maxSize/edge);
      if(!this.active){
        const cap=renderer.soft?(full?815:702):renderer.small?1570:2920;
        return Math.min(dpr*(!renderer.small&&!renderer.soft&&full?1.16:1.),cap/edge,2);
      }
      const area=box.width*box.height,native=value.pixels==='native',fast=value.pixels==='fast';
      const budget=renderer.budget||1;
      const limit=renderer.soft?(full?1140:984):native?6144:fast?2560:Math.min(5312,3540*budget);
      const n=renderer.soft?550000:native?10616832:fast?1920000:3670000*budget*budget;
      const goal=native?dpr:Math.min(3,dpr*(fast?1:1.09));
      return Math.min(goal,limit/edge,Math.sqrt(Math.min(n,window.N5Display.pixels())/area),renderer.maxSize/edge);
    },
    adapt(r,dt){
      if(!this.active||!dt||value.pixels!=='auto'||r.soft||document.hidden)return;
      r.span+=dt;r.frames++;
      if(r.span<2.8)return;
      const fps=r.frames/r.span;r.frames=0;r.span=0;
      // Hysteresis keeps the picture stable around 30/60 Hz refresh rates.
      let k=r.budget;
      if(fps<22)k*=.81;
      else if(fps<28)k*=.91;
      else if(fps>53)k*=1.115;
      else if(fps>38&&k<1)k=Math.min(1,k*1.079);
      k=clamp(k,.574,1.5);
      if(Math.abs(k-r.budget)<.018)return;
      r.budget=k;r.resize();
    }
  };
  return screenMode;
})();

// The local version uses embedded bytes. GitHub Pages serves only the
// requested content-addressed assets. An interrupted fetch can be retried
// without interrupting a running scene or discarding the starter paintings.
async function assetBlob(id){
  if(!data.media)return new Blob(raw(id),{type:id.startsWith('cel-')?'image/png':'application/octet-stream'});
  const [url,len,type]=data.media[id];
  for(let attempt=0;attempt<3;attempt++){
    const cancel=new AbortController();
    const timeout=setTimeout(()=>cancel.abort(),45000+attempt*15000);
    try{
      const response=await fetch(url,{signal:cancel.signal,cache:attempt?'reload':'default'});
      if(!response.ok)throw Error('HTTP '+response.status);
      const file=await response.blob();
      if(file.size!==len)throw Error('Incomplete transfer');
      return file.slice(0,len,type);
    }catch{
      if(attempt===2)throw Error('素材载入中断，请检查网络后重试。');
      await new Promise(resolve=>setTimeout(resolve,450*(attempt+1)));
    }finally{clearTimeout(timeout);}
  }
}
// Units in the controls are percent of the full canvas. A preset follows
// the physical pane even after an orientation change or a left/right swap.
const framing=(()=>{
  const valid=q=>Array.isArray(q)&&q.length===3&&q.every(Number.isFinite)&&
    [-1,0,1].includes(q[0])&&Math.abs(q[1])<=42&&Math.abs(q[2])<=16;
  const key=linked=>'wayfarer/framing/'+(linked?'duet':'solo')+'/1';
  const read=linked=>{
    try{const q=JSON.parse(localStorage.getItem(key(linked)));if(valid(q))return q;}catch{}
    return [linked?-1:0,0,0];
  };
  let solo=read(false),pair=read(true),q=solo;
  let stamp='',sent=0,received=0,timer,dirty=false,drag=0;
  function save(){
    if(duet.secondary||!dirty)return;
    const k=key(duet.linked),value=JSON.stringify(q);
    try{localStorage.setItem(k,value);}catch{}
    dirty=false;
  }
  function seam(){return duet.linked&&duet.width?(duet.right?1-duet.width:duet.width):.5;}
  function horizontal(){
    const cut=seam();
    if(!q[0])return q[1];
    if(!duet.linked)return 20*q[0];
    return (q[0]<0?cut-1:cut)*50;
  }
  function display(){
    const x=Math.round(horizontal()),y=q[2],dual=duet.linked,legacy=dual&&duet.noFrame;
    const next=[dual,legacy,x,y,q[0],seam().toFixed(4)].join(':');
    if(next===stamp)return;
    stamp=next;
    const text=(v,l,r)=>v===0?'居中':(v<0?l:r)+' '+Math.abs(v)+'%';
    update('frameLabel',dual?'双屏同步':'单屏');
    update('frameLeft',dual?'左屏':'偏左');
    update('frameRight',dual?'右屏':'偏右');
    update('frameHint',legacy?'请在两边刷新到同一新版后重新配对。':dual?
      '选左屏或右屏，避开中间黑边。两块屏都可以调。':'单屏和双屏的位置会分开记住。');
    for(const [id,val,desc] of [['frameX',x,text(x,'左','右')],['frameY',y,text(y,'下','上')]]){
      const e=$(id);
      if(+e.value!==val)e.value=val;
      update(id+'Value',desc);e.setAttribute('aria-valuetext',desc);e.disabled=legacy;
    }
    for(const b of document.querySelectorAll('[data-place]')){
      const active=Number(b.dataset.place)===q[0]&&(q[0]!==0||!x&&!y);
      b.setAttribute('aria-pressed',String(active));b.disabled=legacy;
    }
    const marker=$('frameSeam');
    marker.hidden=!dual||seam()<.08||seam()>.92;
    marker.style.left=((seam()-.08)/.84*100)+'%';
  }
  function change(setting,immediate=false){
    if(!valid(setting)||duet.noFrame)return;
    q=setting;display();
    if(immediate)drag=performance.now()+120;
    if(duet.secondary){
      duet.wire?.send({k:'place',q,seq:++sent,drag:immediate});
    }else{
      if(duet.linked)pair=q;else solo=q;
      dirty=true;clearTimeout(timer);
      if(immediate)timer=setTimeout(save,170);else save();
    }
  }
  return {
    setup(){
      for(const b of document.querySelectorAll('[data-place]')){
        b.onclick=()=>{const s=Number(b.dataset.place);change([s,0,s?q[2]:0]);};
      }
      $('frameX').oninput=e=>change([0,+e.target.value,q[2]],true);
      $('frameY').oninput=e=>change([q[0],q[1],+e.target.value],true);
      window.addEventListener('pagehide',save);this.tick(0,true);display();
    },
    // Transition storage explicitly at the session boundary. Never let a
    // guest's copy of the live framing overwrite its own single-screen view.
    flush(){clearTimeout(timer);save();},
    connect(){
      // Each tab keeps its own solo pose even if a sibling shares localStorage.
      q=duet.linked?pair:solo;sent=received=drag=0;stamp='';
      this.tick(0,true);display();
    },
    display,
    receive(m){
      if(!duet.secondary&&valid(m.q)&&Number.isSafeInteger(m.seq)&&m.seq>received){
        received=m.seq;change(m.q,m.drag===true);
      }
    },
    echo(m){
      if(valid(m.q)&&Number.isSafeInteger(m.ack)&&m.ack>=sent){q=m.q;display();}
    },
    packet(c){return {q,ack:received,dx:c.dx,dy:c.dy};},
    tick(dt,force=false){
      if(duet.secondary&&!force)return;
      const c=cam,scale=force||reduced||performance.now()<drag?1:1-Math.exp(-dt*14.5);
      const follow=(old,to)=>Math.abs(old-to)<.00002?to:mix(old,to,scale);
      c.dx=follow(c.dx,duet.noFrame?0:horizontal()/100);
      c.dy=follow(c.dy,duet.noFrame?0:q[2]/100);
    }
  };
})();
/* PeerJS 1.5.5, https://www.npmjs.com/package/peerjs/v/1.5.5
 * Browser bundle. Local changes: defer initialization until pairing,
 * remove the source-map link and the default STUN/TURN configuration.
Copyright (c) 2015 Michelle Bu and Eric Zhang, http://peerjs.com

(The MIT License)

Permission is hereby granted, free of charge, to any person obtaining
a copy of this software and associated documentation files (the
"Software"), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to
permit persons to whom the Software is furnished to do so, subject to
the following conditions:

The above copyright notice and this permission notice shall be
included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE
LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION
OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION
WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
*/
function pairingClient(){
  if(!window.peerjs){
(()=>{function e(e,t,n,r){Object.defineProperty(e,t,{get:n,set:r,enumerable:!0,configurable:!0})}function t(e){return e&&e.__esModule?e.default:e}class n{constructor(){this.chunkedMTU=16300,this._dataCount=1,this.chunk=e=>{let t=[],n=e.byteLength,r=Math.ceil(n/this.chunkedMTU),i=0,s=0;for(;s<n;){let o=Math.min(n,s+this.chunkedMTU),a=e.slice(s,o),c={__peerData:this._dataCount,n:i,data:a,total:r};t.push(c),s=o,i++}return this._dataCount++,t}}}class r{append_buffer(e){this.flush(),this._parts.push(e)}append(e){this._pieces.push(e)}flush(){if(this._pieces.length>0){let e=new Uint8Array(this._pieces);this._parts.push(e),this._pieces=[]}}toArrayBuffer(){let e=[];for(let t of this._parts)e.push(t);return function(e){let t=0;for(let n of e)t+=n.byteLength;let n=new Uint8Array(t),r=0;for(let t of e){let e=new Uint8Array(t.buffer,t.byteOffset,t.byteLength);n.set(e,r),r+=t.byteLength}return n}(e).buffer}constructor(){this.encoder=new TextEncoder,this._pieces=[],this._parts=[]}}function i(e){return new o(e).unpack()}function s(e){let t=new a,n=t.pack(e);return n instanceof Promise?n.then(()=>t.getBuffer()):t.getBuffer()}class o{unpack(){let e,t=this.unpack_uint8();if(t<128)return t;if((224^t)<32)return(224^t)-32;if((e=160^t)<=15)return this.unpack_raw(e);if((e=176^t)<=15)return this.unpack_string(e);if((e=144^t)<=15)return this.unpack_array(e);if((e=128^t)<=15)return this.unpack_map(e);switch(t){case 192:return null;case 193:case 212:case 213:case 214:case 215:return;case 194:return!1;case 195:return!0;case 202:return this.unpack_float();case 203:return this.unpack_double();case 204:return this.unpack_uint8();case 205:return this.unpack_uint16();case 206:return this.unpack_uint32();case 207:return this.unpack_uint64();case 208:return this.unpack_int8();case 209:return this.unpack_int16();case 210:return this.unpack_int32();case 211:return this.unpack_int64();case 216:return e=this.unpack_uint16(),this.unpack_string(e);case 217:return e=this.unpack_uint32(),this.unpack_string(e);case 218:return e=this.unpack_uint16(),this.unpack_raw(e);case 219:return e=this.unpack_uint32(),this.unpack_raw(e);case 220:return e=this.unpack_uint16(),this.unpack_array(e);case 221:return e=this.unpack_uint32(),this.unpack_array(e);case 222:return e=this.unpack_uint16(),this.unpack_map(e);case 223:return e=this.unpack_uint32(),this.unpack_map(e)}}unpack_uint8(){let e=255&this.dataView[this.index];return this.index++,e}unpack_uint16(){let e=this.read(2),t=(255&e[0])*256+(255&e[1]);return this.index+=2,t}unpack_uint32(){let e=this.read(4),t=((256*e[0]+e[1])*256+e[2])*256+e[3];return this.index+=4,t}unpack_uint64(){let e=this.read(8),t=((((((256*e[0]+e[1])*256+e[2])*256+e[3])*256+e[4])*256+e[5])*256+e[6])*256+e[7];return this.index+=8,t}unpack_int8(){let e=this.unpack_uint8();return e<128?e:e-256}unpack_int16(){let e=this.unpack_uint16();return e<32768?e:e-65536}unpack_int32(){let e=this.unpack_uint32();return e<0x80000000?e:e-0x100000000}unpack_int64(){let e=this.unpack_uint64();return e<0x8000000000000000?e:e-0xffffffffffffffff}unpack_raw(e){if(this.length<this.index+e)throw Error(`BinaryPackFailure: index is out of range ${this.index} ${e} ${this.length}`);let t=this.dataBuffer.slice(this.index,this.index+e);return this.index+=e,t}unpack_string(e){let t,n,r=this.read(e),i=0,s="";for(;i<e;)(t=r[i])<160?(n=t,i++):(192^t)<32?(n=(31&t)<<6|63&r[i+1],i+=2):(224^t)<16?(n=(15&t)<<12|(63&r[i+1])<<6|63&r[i+2],i+=3):(n=(7&t)<<18|(63&r[i+1])<<12|(63&r[i+2])<<6|63&r[i+3],i+=4),s+=String.fromCodePoint(n);return this.index+=e,s}unpack_array(e){let t=Array(e);for(let n=0;n<e;n++)t[n]=this.unpack();return t}unpack_map(e){let t={};for(let n=0;n<e;n++)t[this.unpack()]=this.unpack();return t}unpack_float(){let e=this.unpack_uint32();return(0==e>>31?1:-1)*(8388607&e|8388608)*2**((e>>23&255)-127-23)}unpack_double(){let e=this.unpack_uint32(),t=this.unpack_uint32(),n=(e>>20&2047)-1023;return(0==e>>31?1:-1)*((1048575&e|1048576)*2**(n-20)+t*2**(n-52))}read(e){let t=this.index;if(t+e<=this.length)return this.dataView.subarray(t,t+e);throw Error("BinaryPackFailure: read index out of range")}constructor(e){this.index=0,this.dataBuffer=e,this.dataView=new Uint8Array(this.dataBuffer),this.length=this.dataBuffer.byteLength}}class a{getBuffer(){return this._bufferBuilder.toArrayBuffer()}pack(e){if("string"==typeof e)this.pack_string(e);else if("number"==typeof e)Math.floor(e)===e?this.pack_integer(e):this.pack_double(e);else if("boolean"==typeof e)!0===e?this._bufferBuilder.append(195):!1===e&&this._bufferBuilder.append(194);else if(void 0===e)this._bufferBuilder.append(192);else if("object"==typeof e)if(null===e)this._bufferBuilder.append(192);else{let t=e.constructor;if(e instanceof Array){let t=this.pack_array(e);if(t instanceof Promise)return t.then(()=>this._bufferBuilder.flush())}else if(e instanceof ArrayBuffer)this.pack_bin(new Uint8Array(e));else if("BYTES_PER_ELEMENT"in e)this.pack_bin(new Uint8Array(e.buffer,e.byteOffset,e.byteLength));else if(e instanceof Date)this.pack_string(e.toString());else if(e instanceof Blob)return e.arrayBuffer().then(e=>{this.pack_bin(new Uint8Array(e)),this._bufferBuilder.flush()});else if(t==Object||t.toString().startsWith("class")){let t=this.pack_object(e);if(t instanceof Promise)return t.then(()=>this._bufferBuilder.flush())}else throw Error(`Type "${t.toString()}" not yet supported`)}else throw Error(`Type "${typeof e}" not yet supported`);this._bufferBuilder.flush()}pack_bin(e){let t=e.length;if(t<=15)this.pack_uint8(160+t);else if(t<=65535)this._bufferBuilder.append(218),this.pack_uint16(t);else if(t<=0xffffffff)this._bufferBuilder.append(219),this.pack_uint32(t);else throw Error("Invalid length");this._bufferBuilder.append_buffer(e)}pack_string(e){let t=this._textEncoder.encode(e),n=t.length;if(n<=15)this.pack_uint8(176+n);else if(n<=65535)this._bufferBuilder.append(216),this.pack_uint16(n);else if(n<=0xffffffff)this._bufferBuilder.append(217),this.pack_uint32(n);else throw Error("Invalid length");this._bufferBuilder.append_buffer(t)}pack_array(e){let t=e.length;if(t<=15)this.pack_uint8(144+t);else if(t<=65535)this._bufferBuilder.append(220),this.pack_uint16(t);else if(t<=0xffffffff)this._bufferBuilder.append(221),this.pack_uint32(t);else throw Error("Invalid length");let n=r=>{if(r<t){let t=this.pack(e[r]);return t instanceof Promise?t.then(()=>n(r+1)):n(r+1)}};return n(0)}pack_integer(e){if(e>=-32&&e<=127)this._bufferBuilder.append(255&e);else if(e>=0&&e<=255)this._bufferBuilder.append(204),this.pack_uint8(e);else if(e>=-128&&e<=127)this._bufferBuilder.append(208),this.pack_int8(e);else if(e>=0&&e<=65535)this._bufferBuilder.append(205),this.pack_uint16(e);else if(e>=-32768&&e<=32767)this._bufferBuilder.append(209),this.pack_int16(e);else if(e>=0&&e<=0xffffffff)this._bufferBuilder.append(206),this.pack_uint32(e);else if(e>=-0x80000000&&e<=0x7fffffff)this._bufferBuilder.append(210),this.pack_int32(e);else if(e>=-0x8000000000000000&&e<=0x8000000000000000)this._bufferBuilder.append(211),this.pack_int64(e);else if(e>=0&&e<=0xffffffffffffffff)this._bufferBuilder.append(207),this.pack_uint64(e);else throw Error("Invalid integer")}pack_double(e){let t=0;e<0&&(t=1,e=-e);let n=Math.floor(Math.log(e)/Math.LN2),r=Math.floor((e/2**n-1)*0x10000000000000),i=t<<31|n+1023<<20|r/0x100000000&1048575;this._bufferBuilder.append(203),this.pack_int32(i),this.pack_int32(r%0x100000000)}pack_object(e){let t=Object.keys(e),n=t.length;if(n<=15)this.pack_uint8(128+n);else if(n<=65535)this._bufferBuilder.append(222),this.pack_uint16(n);else if(n<=0xffffffff)this._bufferBuilder.append(223),this.pack_uint32(n);else throw Error("Invalid length");let r=n=>{if(n<t.length){let i=t[n];if(e.hasOwnProperty(i)){this.pack(i);let t=this.pack(e[i]);if(t instanceof Promise)return t.then(()=>r(n+1))}return r(n+1)}};return r(0)}pack_uint8(e){this._bufferBuilder.append(e)}pack_uint16(e){this._bufferBuilder.append(e>>8),this._bufferBuilder.append(255&e)}pack_uint32(e){let t=0|e;this._bufferBuilder.append((0xff000000&t)>>>24),this._bufferBuilder.append((0xff0000&t)>>>16),this._bufferBuilder.append((65280&t)>>>8),this._bufferBuilder.append(255&t)}pack_uint64(e){let t=e/0x100000000,n=e%0x100000000;this._bufferBuilder.append((0xff000000&t)>>>24),this._bufferBuilder.append((0xff0000&t)>>>16),this._bufferBuilder.append((65280&t)>>>8),this._bufferBuilder.append(255&t),this._bufferBuilder.append((0xff000000&n)>>>24),this._bufferBuilder.append((0xff0000&n)>>>16),this._bufferBuilder.append((65280&n)>>>8),this._bufferBuilder.append(255&n)}pack_int8(e){this._bufferBuilder.append(255&e)}pack_int16(e){this._bufferBuilder.append((65280&e)>>8),this._bufferBuilder.append(255&e)}pack_int32(e){this._bufferBuilder.append(e>>>24&255),this._bufferBuilder.append((0xff0000&e)>>>16),this._bufferBuilder.append((65280&e)>>>8),this._bufferBuilder.append(255&e)}pack_int64(e){let t=Math.floor(e/0x100000000),n=e%0x100000000;this._bufferBuilder.append((0xff000000&t)>>>24),this._bufferBuilder.append((0xff0000&t)>>>16),this._bufferBuilder.append((65280&t)>>>8),this._bufferBuilder.append(255&t),this._bufferBuilder.append((0xff000000&n)>>>24),this._bufferBuilder.append((0xff0000&n)>>>16),this._bufferBuilder.append((65280&n)>>>8),this._bufferBuilder.append(255&n)}constructor(){this._bufferBuilder=new r,this._textEncoder=new TextEncoder}}"use strict";let c=!0,p=!0;function d(e,t,n){let r=e.match(t);return r&&r.length>=n&&parseInt(r[n],10)}function l(e,t,n){if(!e.RTCPeerConnection)return;let r=e.RTCPeerConnection.prototype,i=r.addEventListener;r.addEventListener=function(e,r){if(e!==t)return i.apply(this,arguments);let s=e=>{let t=n(e);t&&(r.handleEvent?r.handleEvent(t):r(t))};return this._eventMap=this._eventMap||{},this._eventMap[t]||(this._eventMap[t]=new Map),this._eventMap[t].set(r,s),i.apply(this,[e,s])};let s=r.removeEventListener;r.removeEventListener=function(e,n){if(e!==t||!this._eventMap||!this._eventMap[t]||!this._eventMap[t].has(n))return s.apply(this,arguments);let r=this._eventMap[t].get(n);return this._eventMap[t].delete(n),0===this._eventMap[t].size&&delete this._eventMap[t],0===Object.keys(this._eventMap).length&&delete this._eventMap,s.apply(this,[e,r])},Object.defineProperty(r,"on"+t,{get(){return this["_on"+t]},set(e){this["_on"+t]&&(this.removeEventListener(t,this["_on"+t]),delete this["_on"+t]),e&&this.addEventListener(t,this["_on"+t]=e)},enumerable:!0,configurable:!0})}function h(e){return"boolean"!=typeof e?Error("Argument type: "+typeof e+". Please use a boolean."):(c=e,e?"adapter.js logging disabled":"adapter.js logging enabled")}function u(e){return"boolean"!=typeof e?Error("Argument type: "+typeof e+". Please use a boolean."):(p=!e,"adapter.js deprecation warnings "+(e?"disabled":"enabled"))}function f(){"object"==typeof window&&(c||"undefined"!=typeof console&&"function"==typeof console.log&&console.log.apply(console,arguments))}function m(e,t){p&&console.warn(e+" is deprecated, please use "+t+" instead.")}function _(e){return"[object Object]"===Object.prototype.toString.call(e)}function g(e,t,n){let r=n?"outbound-rtp":"inbound-rtp",i=new Map;if(null===t)return i;let s=[];return e.forEach(e=>{"track"===e.type&&e.trackIdentifier===t.id&&s.push(e)}),s.forEach(t=>{e.forEach(n=>{n.type===r&&n.trackId===t.id&&function e(t,n,r){!n||r.has(n.id)||(r.set(n.id,n),Object.keys(n).forEach(i=>{i.endsWith("Id")?e(t,t.get(n[i]),r):i.endsWith("Ids")&&n[i].forEach(n=>{e(t,t.get(n),r)})}))}(e,n,i)})}),i}"use strict";var y={};function C(e,t){let n=e&&e.navigator;if(!n.mediaDevices)return;let r=function(e){if("object"!=typeof e||e.mandatory||e.optional)return e;let t={};return Object.keys(e).forEach(n=>{if("require"===n||"advanced"===n||"mediaSource"===n)return;let r="object"==typeof e[n]?e[n]:{ideal:e[n]};void 0!==r.exact&&"number"==typeof r.exact&&(r.min=r.max=r.exact);let i=function(e,t){return e?e+t.charAt(0).toUpperCase()+t.slice(1):"deviceId"===t?"sourceId":t};if(void 0!==r.ideal){t.optional=t.optional||[];let e={};"number"==typeof r.ideal?(e[i("min",n)]=r.ideal,t.optional.push(e),(e={})[i("max",n)]=r.ideal):e[i("",n)]=r.ideal,t.optional.push(e)}void 0!==r.exact&&"number"!=typeof r.exact?(t.mandatory=t.mandatory||{},t.mandatory[i("",n)]=r.exact):["min","max"].forEach(e=>{void 0!==r[e]&&(t.mandatory=t.mandatory||{},t.mandatory[i(e,n)]=r[e])})}),e.advanced&&(t.optional=(t.optional||[]).concat(e.advanced)),t},i=function(e,i){if(t.version>=61)return i(e);if((e=JSON.parse(JSON.stringify(e)))&&"object"==typeof e.audio){let t=function(e,t,n){t in e&&!(n in e)&&(e[n]=e[t],delete e[t])};t((e=JSON.parse(JSON.stringify(e))).audio,"autoGainControl","googAutoGainControl"),t(e.audio,"noiseSuppression","googNoiseSuppression"),e.audio=r(e.audio)}if(e&&"object"==typeof e.video){let s=e.video.facingMode;s=s&&("object"==typeof s?s:{ideal:s});let o=t.version<66;if(s&&("user"===s.exact||"environment"===s.exact||"user"===s.ideal||"environment"===s.ideal)&&!(n.mediaDevices.getSupportedConstraints&&n.mediaDevices.getSupportedConstraints().facingMode&&!o)){let t;if(delete e.video.facingMode,"environment"===s.exact||"environment"===s.ideal?t=["back","rear"]:("user"===s.exact||"user"===s.ideal)&&(t=["front"]),t)return n.mediaDevices.enumerateDevices().then(n=>{let o=(n=n.filter(e=>"videoinput"===e.kind)).find(e=>t.some(t=>e.label.toLowerCase().includes(t)));return!o&&n.length&&t.includes("back")&&(o=n[n.length-1]),o&&(e.video.deviceId=s.exact?{exact:o.deviceId}:{ideal:o.deviceId}),e.video=r(e.video),f("chrome: "+JSON.stringify(e)),i(e)})}e.video=r(e.video)}return f("chrome: "+JSON.stringify(e)),i(e)},s=function(e){return t.version>=64?e:{name:({PermissionDeniedError:"NotAllowedError",PermissionDismissedError:"NotAllowedError",InvalidStateError:"NotAllowedError",DevicesNotFoundError:"NotFoundError",ConstraintNotSatisfiedError:"OverconstrainedError",TrackStartError:"NotReadableError",MediaDeviceFailedDueToShutdown:"NotAllowedError",MediaDeviceKillSwitchOn:"NotAllowedError",TabCaptureError:"AbortError",ScreenCaptureError:"AbortError",DeviceCaptureError:"AbortError"})[e.name]||e.name,message:e.message,constraint:e.constraint||e.constraintName,toString(){return this.name+(this.message&&": ")+this.message}}};if(n.getUserMedia=(function(e,t,r){i(e,e=>{n.webkitGetUserMedia(e,t,e=>{r&&r(s(e))})})}).bind(n),n.mediaDevices.getUserMedia){let e=n.mediaDevices.getUserMedia.bind(n.mediaDevices);n.mediaDevices.getUserMedia=function(t){return i(t,t=>e(t).then(e=>{if(t.audio&&!e.getAudioTracks().length||t.video&&!e.getVideoTracks().length)throw e.getTracks().forEach(e=>{e.stop()}),new DOMException("","NotFoundError");return e},e=>Promise.reject(s(e))))}}}"use strict";function v(e){e.MediaStream=e.MediaStream||e.webkitMediaStream}function b(e){if("object"!=typeof e||!e.RTCPeerConnection||"ontrack"in e.RTCPeerConnection.prototype)l(e,"track",e=>(e.transceiver||Object.defineProperty(e,"transceiver",{value:{receiver:e.receiver}}),e));else{Object.defineProperty(e.RTCPeerConnection.prototype,"ontrack",{get(){return this._ontrack},set(e){this._ontrack&&this.removeEventListener("track",this._ontrack),this.addEventListener("track",this._ontrack=e)},enumerable:!0,configurable:!0});let t=e.RTCPeerConnection.prototype.setRemoteDescription;e.RTCPeerConnection.prototype.setRemoteDescription=function(){return this._ontrackpoly||(this._ontrackpoly=t=>{t.stream.addEventListener("addtrack",n=>{let r;r=e.RTCPeerConnection.prototype.getReceivers?this.getReceivers().find(e=>e.track&&e.track.id===n.track.id):{track:n.track};let i=new Event("track");i.track=n.track,i.receiver=r,i.transceiver={receiver:r},i.streams=[t.stream],this.dispatchEvent(i)}),t.stream.getTracks().forEach(n=>{let r;r=e.RTCPeerConnection.prototype.getReceivers?this.getReceivers().find(e=>e.track&&e.track.id===n.id):{track:n};let i=new Event("track");i.track=n,i.receiver=r,i.transceiver={receiver:r},i.streams=[t.stream],this.dispatchEvent(i)})},this.addEventListener("addstream",this._ontrackpoly)),t.apply(this,arguments)}}}function T(e){if("object"==typeof e&&e.RTCPeerConnection&&!("getSenders"in e.RTCPeerConnection.prototype)&&"createDTMFSender"in e.RTCPeerConnection.prototype){let t=function(e,t){return{track:t,get dtmf(){return void 0===this._dtmf&&("audio"===t.kind?this._dtmf=e.createDTMFSender(t):this._dtmf=null),this._dtmf},_pc:e}};if(!e.RTCPeerConnection.prototype.getSenders){e.RTCPeerConnection.prototype.getSenders=function(){return this._senders=this._senders||[],this._senders.slice()};let n=e.RTCPeerConnection.prototype.addTrack;e.RTCPeerConnection.prototype.addTrack=function(e,r){let i=n.apply(this,arguments);return i||(i=t(this,e),this._senders.push(i)),i};let r=e.RTCPeerConnection.prototype.removeTrack;e.RTCPeerConnection.prototype.removeTrack=function(e){r.apply(this,arguments);let t=this._senders.indexOf(e);-1!==t&&this._senders.splice(t,1)}}let n=e.RTCPeerConnection.prototype.addStream;e.RTCPeerConnection.prototype.addStream=function(e){this._senders=this._senders||[],n.apply(this,[e]),e.getTracks().forEach(e=>{this._senders.push(t(this,e))})};let r=e.RTCPeerConnection.prototype.removeStream;e.RTCPeerConnection.prototype.removeStream=function(e){this._senders=this._senders||[],r.apply(this,[e]),e.getTracks().forEach(e=>{let t=this._senders.find(t=>t.track===e);t&&this._senders.splice(this._senders.indexOf(t),1)})}}else if("object"==typeof e&&e.RTCPeerConnection&&"getSenders"in e.RTCPeerConnection.prototype&&"createDTMFSender"in e.RTCPeerConnection.prototype&&e.RTCRtpSender&&!("dtmf"in e.RTCRtpSender.prototype)){let t=e.RTCPeerConnection.prototype.getSenders;e.RTCPeerConnection.prototype.getSenders=function(){let e=t.apply(this,[]);return e.forEach(e=>e._pc=this),e},Object.defineProperty(e.RTCRtpSender.prototype,"dtmf",{get(){return void 0===this._dtmf&&("audio"===this.track.kind?this._dtmf=this._pc.createDTMFSender(this.track):this._dtmf=null),this._dtmf}})}}function S(e){if(!("object"==typeof e&&e.RTCPeerConnection&&e.RTCRtpSender&&e.RTCRtpReceiver))return;if(!("getStats"in e.RTCRtpSender.prototype)){let t=e.RTCPeerConnection.prototype.getSenders;t&&(e.RTCPeerConnection.prototype.getSenders=function(){let e=t.apply(this,[]);return e.forEach(e=>e._pc=this),e});let n=e.RTCPeerConnection.prototype.addTrack;n&&(e.RTCPeerConnection.prototype.addTrack=function(){let e=n.apply(this,arguments);return e._pc=this,e}),e.RTCRtpSender.prototype.getStats=function(){let e=this;return this._pc.getStats().then(t=>g(t,e.track,!0))}}if(!("getStats"in e.RTCRtpReceiver.prototype)){let t=e.RTCPeerConnection.prototype.getReceivers;t&&(e.RTCPeerConnection.prototype.getReceivers=function(){let e=t.apply(this,[]);return e.forEach(e=>e._pc=this),e}),l(e,"track",e=>(e.receiver._pc=e.srcElement,e)),e.RTCRtpReceiver.prototype.getStats=function(){let e=this;return this._pc.getStats().then(t=>g(t,e.track,!1))}}if(!("getStats"in e.RTCRtpSender.prototype&&"getStats"in e.RTCRtpReceiver.prototype))return;let t=e.RTCPeerConnection.prototype.getStats;e.RTCPeerConnection.prototype.getStats=function(){if(arguments.length>0&&arguments[0]instanceof e.MediaStreamTrack){let e,t,n,r=arguments[0];return(this.getSenders().forEach(t=>{t.track===r&&(e?n=!0:e=t)}),this.getReceivers().forEach(e=>(e.track===r&&(t?n=!0:t=e),e.track===r)),n||e&&t)?Promise.reject(new DOMException("There are more than one sender or receiver for the track.","InvalidAccessError")):e?e.getStats():t?t.getStats():Promise.reject(new DOMException("There is no sender or receiver for the track.","InvalidAccessError"))}return t.apply(this,arguments)}}function k(e){e.RTCPeerConnection.prototype.getLocalStreams=function(){return this._shimmedLocalStreams=this._shimmedLocalStreams||{},Object.keys(this._shimmedLocalStreams).map(e=>this._shimmedLocalStreams[e][0])};let t=e.RTCPeerConnection.prototype.addTrack;e.RTCPeerConnection.prototype.addTrack=function(e,n){if(!n)return t.apply(this,arguments);this._shimmedLocalStreams=this._shimmedLocalStreams||{};let r=t.apply(this,arguments);return this._shimmedLocalStreams[n.id]?-1===this._shimmedLocalStreams[n.id].indexOf(r)&&this._shimmedLocalStreams[n.id].push(r):this._shimmedLocalStreams[n.id]=[n,r],r};let n=e.RTCPeerConnection.prototype.addStream;e.RTCPeerConnection.prototype.addStream=function(e){this._shimmedLocalStreams=this._shimmedLocalStreams||{},e.getTracks().forEach(e=>{if(this.getSenders().find(t=>t.track===e))throw new DOMException("Track already exists.","InvalidAccessError")});let t=this.getSenders();n.apply(this,arguments);let r=this.getSenders().filter(e=>-1===t.indexOf(e));this._shimmedLocalStreams[e.id]=[e].concat(r)};let r=e.RTCPeerConnection.prototype.removeStream;e.RTCPeerConnection.prototype.removeStream=function(e){return this._shimmedLocalStreams=this._shimmedLocalStreams||{},delete this._shimmedLocalStreams[e.id],r.apply(this,arguments)};let i=e.RTCPeerConnection.prototype.removeTrack;e.RTCPeerConnection.prototype.removeTrack=function(e){return this._shimmedLocalStreams=this._shimmedLocalStreams||{},e&&Object.keys(this._shimmedLocalStreams).forEach(t=>{let n=this._shimmedLocalStreams[t].indexOf(e);-1!==n&&this._shimmedLocalStreams[t].splice(n,1),1===this._shimmedLocalStreams[t].length&&delete this._shimmedLocalStreams[t]}),i.apply(this,arguments)}}function R(e,t){if(!e.RTCPeerConnection)return;if(e.RTCPeerConnection.prototype.addTrack&&t.version>=65)return k(e);let n=e.RTCPeerConnection.prototype.getLocalStreams;e.RTCPeerConnection.prototype.getLocalStreams=function(){let e=n.apply(this);return this._reverseStreams=this._reverseStreams||{},e.map(e=>this._reverseStreams[e.id])};let r=e.RTCPeerConnection.prototype.addStream;e.RTCPeerConnection.prototype.addStream=function(t){if(this._streams=this._streams||{},this._reverseStreams=this._reverseStreams||{},t.getTracks().forEach(e=>{if(this.getSenders().find(t=>t.track===e))throw new DOMException("Track already exists.","InvalidAccessError")}),!this._reverseStreams[t.id]){let n=new e.MediaStream(t.getTracks());this._streams[t.id]=n,this._reverseStreams[n.id]=t,t=n}r.apply(this,[t])};let i=e.RTCPeerConnection.prototype.removeStream;function s(e,t){let n=t.sdp;return Object.keys(e._reverseStreams||[]).forEach(t=>{let r=e._reverseStreams[t],i=e._streams[r.id];n=n.replace(RegExp(i.id,"g"),r.id)}),new RTCSessionDescription({type:t.type,sdp:n})}e.RTCPeerConnection.prototype.removeStream=function(e){this._streams=this._streams||{},this._reverseStreams=this._reverseStreams||{},i.apply(this,[this._streams[e.id]||e]),delete this._reverseStreams[this._streams[e.id]?this._streams[e.id].id:e.id],delete this._streams[e.id]},e.RTCPeerConnection.prototype.addTrack=function(t,n){if("closed"===this.signalingState)throw new DOMException("The RTCPeerConnection's signalingState is 'closed'.","InvalidStateError");let r=[].slice.call(arguments,1);if(1!==r.length||!r[0].getTracks().find(e=>e===t))throw new DOMException("The adapter.js addTrack polyfill only supports a single  stream which is associated with the specified track.","NotSupportedError");if(this.getSenders().find(e=>e.track===t))throw new DOMException("Track already exists.","InvalidAccessError");this._streams=this._streams||{},this._reverseStreams=this._reverseStreams||{};let i=this._streams[n.id];if(i)i.addTrack(t),Promise.resolve().then(()=>{this.dispatchEvent(new Event("negotiationneeded"))});else{let r=new e.MediaStream([t]);this._streams[n.id]=r,this._reverseStreams[r.id]=n,this.addStream(r)}return this.getSenders().find(e=>e.track===t)},["createOffer","createAnswer"].forEach(function(t){let n=e.RTCPeerConnection.prototype[t];e.RTCPeerConnection.prototype[t]=({[t](){let e=arguments,t=arguments.length&&"function"==typeof arguments[0];return t?n.apply(this,[t=>{let n=s(this,t);e[0].apply(null,[n])},t=>{e[1]&&e[1].apply(null,t)},arguments[2]]):n.apply(this,arguments).then(e=>s(this,e))}})[t]});let o=e.RTCPeerConnection.prototype.setLocalDescription;e.RTCPeerConnection.prototype.setLocalDescription=function(){var e,t;let n;return arguments.length&&arguments[0].type?(arguments[0]=(e=this,t=arguments[0],n=t.sdp,Object.keys(e._reverseStreams||[]).forEach(t=>{let r=e._reverseStreams[t],i=e._streams[r.id];n=n.replace(RegExp(r.id,"g"),i.id)}),new RTCSessionDescription({type:t.type,sdp:n})),o.apply(this,arguments)):o.apply(this,arguments)};let a=Object.getOwnPropertyDescriptor(e.RTCPeerConnection.prototype,"localDescription");Object.defineProperty(e.RTCPeerConnection.prototype,"localDescription",{get(){let e=a.get.apply(this);return""===e.type?e:s(this,e)}}),e.RTCPeerConnection.prototype.removeTrack=function(e){let t;if("closed"===this.signalingState)throw new DOMException("The RTCPeerConnection's signalingState is 'closed'.","InvalidStateError");if(!e._pc)throw new DOMException("Argument 1 of RTCPeerConnection.removeTrack does not implement interface RTCRtpSender.","TypeError");if(e._pc!==this)throw new DOMException("Sender was not created by this connection.","InvalidAccessError");this._streams=this._streams||{},Object.keys(this._streams).forEach(n=>{this._streams[n].getTracks().find(t=>e.track===t)&&(t=this._streams[n])}),t&&(1===t.getTracks().length?this.removeStream(this._reverseStreams[t.id]):t.removeTrack(e.track),this.dispatchEvent(new Event("negotiationneeded")))}}function P(e,t){!e.RTCPeerConnection&&e.webkitRTCPeerConnection&&(e.RTCPeerConnection=e.webkitRTCPeerConnection),e.RTCPeerConnection&&t.version<53&&["setLocalDescription","setRemoteDescription","addIceCandidate"].forEach(function(t){let n=e.RTCPeerConnection.prototype[t];e.RTCPeerConnection.prototype[t]=({[t](){return arguments[0]=new("addIceCandidate"===t?e.RTCIceCandidate:e.RTCSessionDescription)(arguments[0]),n.apply(this,arguments)}})[t]})}function w(e,t){l(e,"negotiationneeded",e=>{let n=e.target;if(!(t.version<72)&&(!n.getConfiguration||"plan-b"!==n.getConfiguration().sdpSemantics)||"stable"===n.signalingState)return e})}"use strict";e(y,"shimMediaStream",()=>v),e(y,"shimOnTrack",()=>b),e(y,"shimGetSendersWithDtmf",()=>T),e(y,"shimSenderReceiverGetStats",()=>S),e(y,"shimAddTrackRemoveTrackWithNative",()=>k),e(y,"shimAddTrackRemoveTrack",()=>R),e(y,"shimPeerConnection",()=>P),e(y,"fixNegotiationNeeded",()=>w),e(y,"shimGetUserMedia",()=>C);var E={};function x(e,t){let n=e&&e.navigator,r=e&&e.MediaStreamTrack;if(n.getUserMedia=function(e,t,r){m("navigator.getUserMedia","navigator.mediaDevices.getUserMedia"),n.mediaDevices.getUserMedia(e).then(t,r)},!(t.version>55&&"autoGainControl"in n.mediaDevices.getSupportedConstraints())){let e=function(e,t,n){t in e&&!(n in e)&&(e[n]=e[t],delete e[t])},t=n.mediaDevices.getUserMedia.bind(n.mediaDevices);if(n.mediaDevices.getUserMedia=function(n){return"object"==typeof n&&"object"==typeof n.audio&&(e((n=JSON.parse(JSON.stringify(n))).audio,"autoGainControl","mozAutoGainControl"),e(n.audio,"noiseSuppression","mozNoiseSuppression")),t(n)},r&&r.prototype.getSettings){let t=r.prototype.getSettings;r.prototype.getSettings=function(){let n=t.apply(this,arguments);return e(n,"mozAutoGainControl","autoGainControl"),e(n,"mozNoiseSuppression","noiseSuppression"),n}}if(r&&r.prototype.applyConstraints){let t=r.prototype.applyConstraints;r.prototype.applyConstraints=function(n){return"audio"===this.kind&&"object"==typeof n&&(e(n=JSON.parse(JSON.stringify(n)),"autoGainControl","mozAutoGainControl"),e(n,"noiseSuppression","mozNoiseSuppression")),t.apply(this,[n])}}}}"use strict";function D(e,t){e.navigator.mediaDevices&&"getDisplayMedia"in e.navigator.mediaDevices||e.navigator.mediaDevices&&(e.navigator.mediaDevices.getDisplayMedia=function(n){if(!(n&&n.video)){let e=new DOMException("getDisplayMedia without video constraints is undefined");return e.name="NotFoundError",e.code=8,Promise.reject(e)}return!0===n.video?n.video={mediaSource:t}:n.video.mediaSource=t,e.navigator.mediaDevices.getUserMedia(n)})}"use strict";function I(e){"object"==typeof e&&e.RTCTrackEvent&&"receiver"in e.RTCTrackEvent.prototype&&!("transceiver"in e.RTCTrackEvent.prototype)&&Object.defineProperty(e.RTCTrackEvent.prototype,"transceiver",{get(){return{receiver:this.receiver}}})}function M(e,t){if("object"!=typeof e||!(e.RTCPeerConnection||e.mozRTCPeerConnection))return;!e.RTCPeerConnection&&e.mozRTCPeerConnection&&(e.RTCPeerConnection=e.mozRTCPeerConnection),t.version<53&&["setLocalDescription","setRemoteDescription","addIceCandidate"].forEach(function(t){let n=e.RTCPeerConnection.prototype[t];e.RTCPeerConnection.prototype[t]=({[t](){return arguments[0]=new("addIceCandidate"===t?e.RTCIceCandidate:e.RTCSessionDescription)(arguments[0]),n.apply(this,arguments)}})[t]});let n={inboundrtp:"inbound-rtp",outboundrtp:"outbound-rtp",candidatepair:"candidate-pair",localcandidate:"local-candidate",remotecandidate:"remote-candidate"},r=e.RTCPeerConnection.prototype.getStats;e.RTCPeerConnection.prototype.getStats=function(){let[e,i,s]=arguments;return r.apply(this,[e||null]).then(e=>{if(t.version<53&&!i)try{e.forEach(e=>{e.type=n[e.type]||e.type})}catch(t){if("TypeError"!==t.name)throw t;e.forEach((t,r)=>{e.set(r,Object.assign({},t,{type:n[t.type]||t.type}))})}return e}).then(i,s)}}function O(e){if(!("object"==typeof e&&e.RTCPeerConnection&&e.RTCRtpSender)||e.RTCRtpSender&&"getStats"in e.RTCRtpSender.prototype)return;let t=e.RTCPeerConnection.prototype.getSenders;t&&(e.RTCPeerConnection.prototype.getSenders=function(){let e=t.apply(this,[]);return e.forEach(e=>e._pc=this),e});let n=e.RTCPeerConnection.prototype.addTrack;n&&(e.RTCPeerConnection.prototype.addTrack=function(){let e=n.apply(this,arguments);return e._pc=this,e}),e.RTCRtpSender.prototype.getStats=function(){return this.track?this._pc.getStats(this.track):Promise.resolve(new Map)}}function L(e){if(!("object"==typeof e&&e.RTCPeerConnection&&e.RTCRtpSender)||e.RTCRtpSender&&"getStats"in e.RTCRtpReceiver.prototype)return;let t=e.RTCPeerConnection.prototype.getReceivers;t&&(e.RTCPeerConnection.prototype.getReceivers=function(){let e=t.apply(this,[]);return e.forEach(e=>e._pc=this),e}),l(e,"track",e=>(e.receiver._pc=e.srcElement,e)),e.RTCRtpReceiver.prototype.getStats=function(){return this._pc.getStats(this.track)}}function A(e){!e.RTCPeerConnection||"removeStream"in e.RTCPeerConnection.prototype||(e.RTCPeerConnection.prototype.removeStream=function(e){m("removeStream","removeTrack"),this.getSenders().forEach(t=>{t.track&&e.getTracks().includes(t.track)&&this.removeTrack(t)})})}function j(e){e.DataChannel&&!e.RTCDataChannel&&(e.RTCDataChannel=e.DataChannel)}function B(e){if(!("object"==typeof e&&e.RTCPeerConnection))return;let t=e.RTCPeerConnection.prototype.addTransceiver;t&&(e.RTCPeerConnection.prototype.addTransceiver=function(){this.setParametersPromises=[];let e=arguments[1]&&arguments[1].sendEncodings;void 0===e&&(e=[]);let n=(e=[...e]).length>0;n&&e.forEach(e=>{if("rid"in e&&!/^[a-z0-9]{0,16}$/i.test(e.rid))throw TypeError("Invalid RID value provided.");if("scaleResolutionDownBy"in e&&!(parseFloat(e.scaleResolutionDownBy)>=1))throw RangeError("scale_resolution_down_by must be >= 1.0");if("maxFramerate"in e&&!(parseFloat(e.maxFramerate)>=0))throw RangeError("max_framerate must be >= 0.0")});let r=t.apply(this,arguments);if(n){let{sender:t}=r,n=t.getParameters();"encodings"in n&&(1!==n.encodings.length||0!==Object.keys(n.encodings[0]).length)||(n.encodings=e,t.sendEncodings=e,this.setParametersPromises.push(t.setParameters(n).then(()=>{delete t.sendEncodings}).catch(()=>{delete t.sendEncodings})))}return r})}function U(e){if(!("object"==typeof e&&e.RTCRtpSender))return;let t=e.RTCRtpSender.prototype.getParameters;t&&(e.RTCRtpSender.prototype.getParameters=function(){let e=t.apply(this,arguments);return"encodings"in e||(e.encodings=[].concat(this.sendEncodings||[{}])),e})}function F(e){if(!("object"==typeof e&&e.RTCPeerConnection))return;let t=e.RTCPeerConnection.prototype.createOffer;e.RTCPeerConnection.prototype.createOffer=function(){return this.setParametersPromises&&this.setParametersPromises.length?Promise.all(this.setParametersPromises).then(()=>t.apply(this,arguments)).finally(()=>{this.setParametersPromises=[]}):t.apply(this,arguments)}}function N(e){if(!("object"==typeof e&&e.RTCPeerConnection))return;let t=e.RTCPeerConnection.prototype.createAnswer;e.RTCPeerConnection.prototype.createAnswer=function(){return this.setParametersPromises&&this.setParametersPromises.length?Promise.all(this.setParametersPromises).then(()=>t.apply(this,arguments)).finally(()=>{this.setParametersPromises=[]}):t.apply(this,arguments)}}"use strict";e(E,"shimOnTrack",()=>I),e(E,"shimPeerConnection",()=>M),e(E,"shimSenderGetStats",()=>O),e(E,"shimReceiverGetStats",()=>L),e(E,"shimRemoveStream",()=>A),e(E,"shimRTCDataChannel",()=>j),e(E,"shimAddTransceiver",()=>B),e(E,"shimGetParameters",()=>U),e(E,"shimCreateOffer",()=>F),e(E,"shimCreateAnswer",()=>N),e(E,"shimGetUserMedia",()=>x),e(E,"shimGetDisplayMedia",()=>D);var z={};function $(e){if("object"==typeof e&&e.RTCPeerConnection){if("getLocalStreams"in e.RTCPeerConnection.prototype||(e.RTCPeerConnection.prototype.getLocalStreams=function(){return this._localStreams||(this._localStreams=[]),this._localStreams}),!("addStream"in e.RTCPeerConnection.prototype)){let t=e.RTCPeerConnection.prototype.addTrack;e.RTCPeerConnection.prototype.addStream=function(e){this._localStreams||(this._localStreams=[]),this._localStreams.includes(e)||this._localStreams.push(e),e.getAudioTracks().forEach(n=>t.call(this,n,e)),e.getVideoTracks().forEach(n=>t.call(this,n,e))},e.RTCPeerConnection.prototype.addTrack=function(e,...n){return n&&n.forEach(e=>{this._localStreams?this._localStreams.includes(e)||this._localStreams.push(e):this._localStreams=[e]}),t.apply(this,arguments)}}"removeStream"in e.RTCPeerConnection.prototype||(e.RTCPeerConnection.prototype.removeStream=function(e){this._localStreams||(this._localStreams=[]);let t=this._localStreams.indexOf(e);if(-1===t)return;this._localStreams.splice(t,1);let n=e.getTracks();this.getSenders().forEach(e=>{n.includes(e.track)&&this.removeTrack(e)})})}}function V(e){if("object"==typeof e&&e.RTCPeerConnection&&("getRemoteStreams"in e.RTCPeerConnection.prototype||(e.RTCPeerConnection.prototype.getRemoteStreams=function(){return this._remoteStreams?this._remoteStreams:[]}),!("onaddstream"in e.RTCPeerConnection.prototype))){Object.defineProperty(e.RTCPeerConnection.prototype,"onaddstream",{get(){return this._onaddstream},set(e){this._onaddstream&&(this.removeEventListener("addstream",this._onaddstream),this.removeEventListener("track",this._onaddstreampoly)),this.addEventListener("addstream",this._onaddstream=e),this.addEventListener("track",this._onaddstreampoly=e=>{e.streams.forEach(e=>{if(this._remoteStreams||(this._remoteStreams=[]),this._remoteStreams.includes(e))return;this._remoteStreams.push(e);let t=new Event("addstream");t.stream=e,this.dispatchEvent(t)})})}});let t=e.RTCPeerConnection.prototype.setRemoteDescription;e.RTCPeerConnection.prototype.setRemoteDescription=function(){let e=this;return this._onaddstreampoly||this.addEventListener("track",this._onaddstreampoly=function(t){t.streams.forEach(t=>{if(e._remoteStreams||(e._remoteStreams=[]),e._remoteStreams.indexOf(t)>=0)return;e._remoteStreams.push(t);let n=new Event("addstream");n.stream=t,e.dispatchEvent(n)})}),t.apply(e,arguments)}}}function G(e){if("object"!=typeof e||!e.RTCPeerConnection)return;let t=e.RTCPeerConnection.prototype,n=t.createOffer,r=t.createAnswer,i=t.setLocalDescription,s=t.setRemoteDescription,o=t.addIceCandidate;t.createOffer=function(e,t){let r=arguments.length>=2?arguments[2]:arguments[0],i=n.apply(this,[r]);return t?(i.then(e,t),Promise.resolve()):i},t.createAnswer=function(e,t){let n=arguments.length>=2?arguments[2]:arguments[0],i=r.apply(this,[n]);return t?(i.then(e,t),Promise.resolve()):i};let a=function(e,t,n){let r=i.apply(this,[e]);return n?(r.then(t,n),Promise.resolve()):r};t.setLocalDescription=a,t.setRemoteDescription=a=function(e,t,n){let r=s.apply(this,[e]);return n?(r.then(t,n),Promise.resolve()):r},t.addIceCandidate=function(e,t,n){let r=o.apply(this,[e]);return n?(r.then(t,n),Promise.resolve()):r}}function J(e){let t=e&&e.navigator;if(t.mediaDevices&&t.mediaDevices.getUserMedia){let e=t.mediaDevices,n=e.getUserMedia.bind(e);t.mediaDevices.getUserMedia=e=>n(W(e))}!t.getUserMedia&&t.mediaDevices&&t.mediaDevices.getUserMedia&&(t.getUserMedia=(function(e,n,r){t.mediaDevices.getUserMedia(e).then(n,r)}).bind(t))}function W(e){return e&&void 0!==e.video?Object.assign({},e,{video:function e(t){return _(t)?Object.keys(t).reduce(function(n,r){let i=_(t[r]),s=i?e(t[r]):t[r],o=i&&!Object.keys(s).length;return void 0===s||o?n:Object.assign(n,{[r]:s})},{}):t}(e.video)}):e}function Y(e){if(!e.RTCPeerConnection)return;let t=e.RTCPeerConnection;e.RTCPeerConnection=function(e,n){if(e&&e.iceServers){let t=[];for(let n=0;n<e.iceServers.length;n++){let r=e.iceServers[n];void 0===r.urls&&r.url?(m("RTCIceServer.url","RTCIceServer.urls"),(r=JSON.parse(JSON.stringify(r))).urls=r.url,delete r.url,t.push(r)):t.push(e.iceServers[n])}e.iceServers=t}return new t(e,n)},e.RTCPeerConnection.prototype=t.prototype,"generateCertificate"in t&&Object.defineProperty(e.RTCPeerConnection,"generateCertificate",{get:()=>t.generateCertificate})}function H(e){"object"==typeof e&&e.RTCTrackEvent&&"receiver"in e.RTCTrackEvent.prototype&&!("transceiver"in e.RTCTrackEvent.prototype)&&Object.defineProperty(e.RTCTrackEvent.prototype,"transceiver",{get(){return{receiver:this.receiver}}})}function K(e){let t=e.RTCPeerConnection.prototype.createOffer;e.RTCPeerConnection.prototype.createOffer=function(e){if(e){void 0!==e.offerToReceiveAudio&&(e.offerToReceiveAudio=!!e.offerToReceiveAudio);let t=this.getTransceivers().find(e=>"audio"===e.receiver.track.kind);!1===e.offerToReceiveAudio&&t?"sendrecv"===t.direction?t.setDirection?t.setDirection("sendonly"):t.direction="sendonly":"recvonly"===t.direction&&(t.setDirection?t.setDirection("inactive"):t.direction="inactive"):!0!==e.offerToReceiveAudio||t||this.addTransceiver("audio",{direction:"recvonly"}),void 0!==e.offerToReceiveVideo&&(e.offerToReceiveVideo=!!e.offerToReceiveVideo);let n=this.getTransceivers().find(e=>"video"===e.receiver.track.kind);!1===e.offerToReceiveVideo&&n?"sendrecv"===n.direction?n.setDirection?n.setDirection("sendonly"):n.direction="sendonly":"recvonly"===n.direction&&(n.setDirection?n.setDirection("inactive"):n.direction="inactive"):!0!==e.offerToReceiveVideo||n||this.addTransceiver("video",{direction:"recvonly"})}return t.apply(this,arguments)}}function X(e){"object"!=typeof e||e.AudioContext||(e.AudioContext=e.webkitAudioContext)}e(z,"shimLocalStreamsAPI",()=>$),e(z,"shimRemoteStreamsAPI",()=>V),e(z,"shimCallbacksAPI",()=>G),e(z,"shimGetUserMedia",()=>J),e(z,"shimConstraints",()=>W),e(z,"shimRTCIceServerUrls",()=>Y),e(z,"shimTrackEventTransceiver",()=>H),e(z,"shimCreateOfferLegacy",()=>K),e(z,"shimAudioContext",()=>X);var Q={};"use strict";e(Q,"shimRTCIceCandidate",()=>ee),e(Q,"shimRTCIceCandidateRelayProtocol",()=>et),e(Q,"shimMaxMessageSize",()=>en),e(Q,"shimSendThrowTypeError",()=>er),e(Q,"shimConnectionState",()=>ei),e(Q,"removeExtmapAllowMixed",()=>es),e(Q,"shimAddIceCandidateNullOrEmpty",()=>eo),e(Q,"shimParameterlessSetLocalDescription",()=>ea);var q={};"use strict";let Z={};function ee(e){if(!e.RTCIceCandidate||e.RTCIceCandidate&&"foundation"in e.RTCIceCandidate.prototype)return;let n=e.RTCIceCandidate;e.RTCIceCandidate=function(e){if("object"==typeof e&&e.candidate&&0===e.candidate.indexOf("a=")&&((e=JSON.parse(JSON.stringify(e))).candidate=e.candidate.substring(2)),e.candidate&&e.candidate.length){let r=new n(e),i=t(q).parseCandidate(e.candidate);for(let e in i)e in r||Object.defineProperty(r,e,{value:i[e]});return r.toJSON=function(){return{candidate:r.candidate,sdpMid:r.sdpMid,sdpMLineIndex:r.sdpMLineIndex,usernameFragment:r.usernameFragment}},r}return new n(e)},e.RTCIceCandidate.prototype=n.prototype,l(e,"icecandidate",t=>(t.candidate&&Object.defineProperty(t,"candidate",{value:new e.RTCIceCandidate(t.candidate),writable:"false"}),t))}function et(e){!e.RTCIceCandidate||e.RTCIceCandidate&&"relayProtocol"in e.RTCIceCandidate.prototype||l(e,"icecandidate",e=>{if(e.candidate){let n=t(q).parseCandidate(e.candidate.candidate);"relay"===n.type&&(e.candidate.relayProtocol=({0:"tls",1:"tcp",2:"udp"})[n.priority>>24])}return e})}function en(e,n){if(!e.RTCPeerConnection)return;"sctp"in e.RTCPeerConnection.prototype||Object.defineProperty(e.RTCPeerConnection.prototype,"sctp",{get(){return void 0===this._sctp?null:this._sctp}});let r=function(e){if(!e||!e.sdp)return!1;let n=t(q).splitSections(e.sdp);return n.shift(),n.some(e=>{let n=t(q).parseMLine(e);return n&&"application"===n.kind&&-1!==n.protocol.indexOf("SCTP")})},i=function(e){let t=e.sdp.match(/mozilla...THIS_IS_SDPARTA-(\d+)/);if(null===t||t.length<2)return -1;let n=parseInt(t[1],10);return n!=n?-1:n},s=function(e){let t=65536;return"firefox"===n.browser&&(t=n.version<57?-1===e?16384:0x7ffffff5:n.version<60?57===n.version?65535:65536:0x7ffffff5),t},o=function(e,r){let i=65536;"firefox"===n.browser&&57===n.version&&(i=65535);let s=t(q).matchPrefix(e.sdp,"a=max-message-size:");return s.length>0?i=parseInt(s[0].substring(19),10):"firefox"===n.browser&&-1!==r&&(i=0x7ffffff5),i},a=e.RTCPeerConnection.prototype.setRemoteDescription;e.RTCPeerConnection.prototype.setRemoteDescription=function(){if(this._sctp=null,"chrome"===n.browser&&n.version>=76){let{sdpSemantics:e}=this.getConfiguration();"plan-b"===e&&Object.defineProperty(this,"sctp",{get(){return void 0===this._sctp?null:this._sctp},enumerable:!0,configurable:!0})}if(r(arguments[0])){let e,t=i(arguments[0]),n=s(t),r=o(arguments[0],t);e=0===n&&0===r?Number.POSITIVE_INFINITY:0===n||0===r?Math.max(n,r):Math.min(n,r);let a={};Object.defineProperty(a,"maxMessageSize",{get:()=>e}),this._sctp=a}return a.apply(this,arguments)}}function er(e){if(!(e.RTCPeerConnection&&"createDataChannel"in e.RTCPeerConnection.prototype))return;function t(e,t){let n=e.send;e.send=function(){let r=arguments[0],i=r.length||r.size||r.byteLength;if("open"===e.readyState&&t.sctp&&i>t.sctp.maxMessageSize)throw TypeError("Message too large (can send a maximum of "+t.sctp.maxMessageSize+" bytes)");return n.apply(e,arguments)}}let n=e.RTCPeerConnection.prototype.createDataChannel;e.RTCPeerConnection.prototype.createDataChannel=function(){let e=n.apply(this,arguments);return t(e,this),e},l(e,"datachannel",e=>(t(e.channel,e.target),e))}function ei(e){if(!e.RTCPeerConnection||"connectionState"in e.RTCPeerConnection.prototype)return;let t=e.RTCPeerConnection.prototype;Object.defineProperty(t,"connectionState",{get(){return({completed:"connected",checking:"connecting"})[this.iceConnectionState]||this.iceConnectionState},enumerable:!0,configurable:!0}),Object.defineProperty(t,"onconnectionstatechange",{get(){return this._onconnectionstatechange||null},set(e){this._onconnectionstatechange&&(this.removeEventListener("connectionstatechange",this._onconnectionstatechange),delete this._onconnectionstatechange),e&&this.addEventListener("connectionstatechange",this._onconnectionstatechange=e)},enumerable:!0,configurable:!0}),["setLocalDescription","setRemoteDescription"].forEach(e=>{let n=t[e];t[e]=function(){return this._connectionstatechangepoly||(this._connectionstatechangepoly=e=>{let t=e.target;if(t._lastConnectionState!==t.connectionState){t._lastConnectionState=t.connectionState;let n=new Event("connectionstatechange",e);t.dispatchEvent(n)}return e},this.addEventListener("iceconnectionstatechange",this._connectionstatechangepoly)),n.apply(this,arguments)}})}function es(e,t){if(!e.RTCPeerConnection||"chrome"===t.browser&&t.version>=71||"safari"===t.browser&&t.version>=605)return;let n=e.RTCPeerConnection.prototype.setRemoteDescription;e.RTCPeerConnection.prototype.setRemoteDescription=function(t){if(t&&t.sdp&&-1!==t.sdp.indexOf("\na=extmap-allow-mixed")){let n=t.sdp.split("\n").filter(e=>"a=extmap-allow-mixed"!==e.trim()).join("\n");e.RTCSessionDescription&&t instanceof e.RTCSessionDescription?arguments[0]=new e.RTCSessionDescription({type:t.type,sdp:n}):t.sdp=n}return n.apply(this,arguments)}}function eo(e,t){if(!(e.RTCPeerConnection&&e.RTCPeerConnection.prototype))return;let n=e.RTCPeerConnection.prototype.addIceCandidate;n&&0!==n.length&&(e.RTCPeerConnection.prototype.addIceCandidate=function(){return arguments[0]?("chrome"===t.browser&&t.version<78||"firefox"===t.browser&&t.version<68||"safari"===t.browser)&&arguments[0]&&""===arguments[0].candidate?Promise.resolve():n.apply(this,arguments):(arguments[1]&&arguments[1].apply(null),Promise.resolve())})}function ea(e,t){if(!(e.RTCPeerConnection&&e.RTCPeerConnection.prototype))return;let n=e.RTCPeerConnection.prototype.setLocalDescription;n&&0!==n.length&&(e.RTCPeerConnection.prototype.setLocalDescription=function(){let e=arguments[0]||{};if("object"!=typeof e||e.type&&e.sdp)return n.apply(this,arguments);if(!(e={type:e.type,sdp:e.sdp}).type)switch(this.signalingState){case"stable":case"have-local-offer":case"have-remote-pranswer":e.type="offer";break;default:e.type="answer"}return e.sdp||"offer"!==e.type&&"answer"!==e.type?n.apply(this,[e]):("offer"===e.type?this.createOffer:this.createAnswer).apply(this).then(e=>n.apply(this,[e]))})}"use strict";Z.generateIdentifier=function(){return Math.random().toString(36).substring(2,12)},Z.localCName=Z.generateIdentifier(),Z.splitLines=function(e){return e.trim().split("\n").map(e=>e.trim())},Z.splitSections=function(e){return e.split("\nm=").map((e,t)=>(t>0?"m="+e:e).trim()+"\r\n")},Z.getDescription=function(e){let t=Z.splitSections(e);return t&&t[0]},Z.getMediaSections=function(e){let t=Z.splitSections(e);return t.shift(),t},Z.matchPrefix=function(e,t){return Z.splitLines(e).filter(e=>0===e.indexOf(t))},Z.parseCandidate=function(e){let t,n={foundation:(t=0===e.indexOf("a=candidate:")?e.substring(12).split(" "):e.substring(10).split(" "))[0],component:{1:"rtp",2:"rtcp"}[t[1]]||t[1],protocol:t[2].toLowerCase(),priority:parseInt(t[3],10),ip:t[4],address:t[4],port:parseInt(t[5],10),type:t[7]};for(let e=8;e<t.length;e+=2)switch(t[e]){case"raddr":n.relatedAddress=t[e+1];break;case"rport":n.relatedPort=parseInt(t[e+1],10);break;case"tcptype":n.tcpType=t[e+1];break;case"ufrag":n.ufrag=t[e+1],n.usernameFragment=t[e+1];break;default:void 0===n[t[e]]&&(n[t[e]]=t[e+1])}return n},Z.writeCandidate=function(e){let t=[];t.push(e.foundation);let n=e.component;"rtp"===n?t.push(1):"rtcp"===n?t.push(2):t.push(n),t.push(e.protocol.toUpperCase()),t.push(e.priority),t.push(e.address||e.ip),t.push(e.port);let r=e.type;return t.push("typ"),t.push(r),"host"!==r&&e.relatedAddress&&e.relatedPort&&(t.push("raddr"),t.push(e.relatedAddress),t.push("rport"),t.push(e.relatedPort)),e.tcpType&&"tcp"===e.protocol.toLowerCase()&&(t.push("tcptype"),t.push(e.tcpType)),(e.usernameFragment||e.ufrag)&&(t.push("ufrag"),t.push(e.usernameFragment||e.ufrag)),"candidate:"+t.join(" ")},Z.parseIceOptions=function(e){return e.substring(14).split(" ")},Z.parseRtpMap=function(e){let t=e.substring(9).split(" "),n={payloadType:parseInt(t.shift(),10)};return n.name=(t=t[0].split("/"))[0],n.clockRate=parseInt(t[1],10),n.channels=3===t.length?parseInt(t[2],10):1,n.numChannels=n.channels,n},Z.writeRtpMap=function(e){let t=e.payloadType;void 0!==e.preferredPayloadType&&(t=e.preferredPayloadType);let n=e.channels||e.numChannels||1;return"a=rtpmap:"+t+" "+e.name+"/"+e.clockRate+(1!==n?"/"+n:"")+"\r\n"},Z.parseExtmap=function(e){let t=e.substring(9).split(" ");return{id:parseInt(t[0],10),direction:t[0].indexOf("/")>0?t[0].split("/")[1]:"sendrecv",uri:t[1],attributes:t.slice(2).join(" ")}},Z.writeExtmap=function(e){return"a=extmap:"+(e.id||e.preferredId)+(e.direction&&"sendrecv"!==e.direction?"/"+e.direction:"")+" "+e.uri+(e.attributes?" "+e.attributes:"")+"\r\n"},Z.parseFmtp=function(e){let t,n={},r=e.substring(e.indexOf(" ")+1).split(";");for(let e=0;e<r.length;e++)n[(t=r[e].trim().split("="))[0].trim()]=t[1];return n},Z.writeFmtp=function(e){let t="",n=e.payloadType;if(void 0!==e.preferredPayloadType&&(n=e.preferredPayloadType),e.parameters&&Object.keys(e.parameters).length){let r=[];Object.keys(e.parameters).forEach(t=>{void 0!==e.parameters[t]?r.push(t+"="+e.parameters[t]):r.push(t)}),t+="a=fmtp:"+n+" "+r.join(";")+"\r\n"}return t},Z.parseRtcpFb=function(e){let t=e.substring(e.indexOf(" ")+1).split(" ");return{type:t.shift(),parameter:t.join(" ")}},Z.writeRtcpFb=function(e){let t="",n=e.payloadType;return void 0!==e.preferredPayloadType&&(n=e.preferredPayloadType),e.rtcpFeedback&&e.rtcpFeedback.length&&e.rtcpFeedback.forEach(e=>{t+="a=rtcp-fb:"+n+" "+e.type+(e.parameter&&e.parameter.length?" "+e.parameter:"")+"\r\n"}),t},Z.parseSsrcMedia=function(e){let t=e.indexOf(" "),n={ssrc:parseInt(e.substring(7,t),10)},r=e.indexOf(":",t);return r>-1?(n.attribute=e.substring(t+1,r),n.value=e.substring(r+1)):n.attribute=e.substring(t+1),n},Z.parseSsrcGroup=function(e){let t=e.substring(13).split(" ");return{semantics:t.shift(),ssrcs:t.map(e=>parseInt(e,10))}},Z.getMid=function(e){let t=Z.matchPrefix(e,"a=mid:")[0];if(t)return t.substring(6)},Z.parseFingerprint=function(e){let t=e.substring(14).split(" ");return{algorithm:t[0].toLowerCase(),value:t[1].toUpperCase()}},Z.getDtlsParameters=function(e,t){return{role:"auto",fingerprints:Z.matchPrefix(e+t,"a=fingerprint:").map(Z.parseFingerprint)}},Z.writeDtlsParameters=function(e,t){let n="a=setup:"+t+"\r\n";return e.fingerprints.forEach(e=>{n+="a=fingerprint:"+e.algorithm+" "+e.value+"\r\n"}),n},Z.parseCryptoLine=function(e){let t=e.substring(9).split(" ");return{tag:parseInt(t[0],10),cryptoSuite:t[1],keyParams:t[2],sessionParams:t.slice(3)}},Z.writeCryptoLine=function(e){return"a=crypto:"+e.tag+" "+e.cryptoSuite+" "+("object"==typeof e.keyParams?Z.writeCryptoKeyParams(e.keyParams):e.keyParams)+(e.sessionParams?" "+e.sessionParams.join(" "):"")+"\r\n"},Z.parseCryptoKeyParams=function(e){if(0!==e.indexOf("inline:"))return null;let t=e.substring(7).split("|");return{keyMethod:"inline",keySalt:t[0],lifeTime:t[1],mkiValue:t[2]?t[2].split(":")[0]:void 0,mkiLength:t[2]?t[2].split(":")[1]:void 0}},Z.writeCryptoKeyParams=function(e){return e.keyMethod+":"+e.keySalt+(e.lifeTime?"|"+e.lifeTime:"")+(e.mkiValue&&e.mkiLength?"|"+e.mkiValue+":"+e.mkiLength:"")},Z.getCryptoParameters=function(e,t){return Z.matchPrefix(e+t,"a=crypto:").map(Z.parseCryptoLine)},Z.getIceParameters=function(e,t){let n=Z.matchPrefix(e+t,"a=ice-ufrag:")[0],r=Z.matchPrefix(e+t,"a=ice-pwd:")[0];return n&&r?{usernameFragment:n.substring(12),password:r.substring(10)}:null},Z.writeIceParameters=function(e){let t="a=ice-ufrag:"+e.usernameFragment+"\r\na=ice-pwd:"+e.password+"\r\n";return e.iceLite&&(t+="a=ice-lite\r\n"),t},Z.parseRtpParameters=function(e){let t={codecs:[],headerExtensions:[],fecMechanisms:[],rtcp:[]},n=Z.splitLines(e)[0].split(" ");t.profile=n[2];for(let r=3;r<n.length;r++){let i=n[r],s=Z.matchPrefix(e,"a=rtpmap:"+i+" ")[0];if(s){let n=Z.parseRtpMap(s),r=Z.matchPrefix(e,"a=fmtp:"+i+" ");switch(n.parameters=r.length?Z.parseFmtp(r[0]):{},n.rtcpFeedback=Z.matchPrefix(e,"a=rtcp-fb:"+i+" ").map(Z.parseRtcpFb),t.codecs.push(n),n.name.toUpperCase()){case"RED":case"ULPFEC":t.fecMechanisms.push(n.name.toUpperCase())}}}Z.matchPrefix(e,"a=extmap:").forEach(e=>{t.headerExtensions.push(Z.parseExtmap(e))});let r=Z.matchPrefix(e,"a=rtcp-fb:* ").map(Z.parseRtcpFb);return t.codecs.forEach(e=>{r.forEach(t=>{e.rtcpFeedback.find(e=>e.type===t.type&&e.parameter===t.parameter)||e.rtcpFeedback.push(t)})}),t},Z.writeRtpDescription=function(e,t){let n="";n+="m="+e+" ",n+=t.codecs.length>0?"9":"0",n+=" "+(t.profile||"UDP/TLS/RTP/SAVPF")+" ",n+=t.codecs.map(e=>void 0!==e.preferredPayloadType?e.preferredPayloadType:e.payloadType).join(" ")+"\r\n",n+="c=IN IP4 0.0.0.0\r\n",n+="a=rtcp:9 IN IP4 0.0.0.0\r\n",t.codecs.forEach(e=>{n+=Z.writeRtpMap(e),n+=Z.writeFmtp(e),n+=Z.writeRtcpFb(e)});let r=0;return t.codecs.forEach(e=>{e.maxptime>r&&(r=e.maxptime)}),r>0&&(n+="a=maxptime:"+r+"\r\n"),t.headerExtensions&&t.headerExtensions.forEach(e=>{n+=Z.writeExtmap(e)}),n},Z.parseRtpEncodingParameters=function(e){let t,n=[],r=Z.parseRtpParameters(e),i=-1!==r.fecMechanisms.indexOf("RED"),s=-1!==r.fecMechanisms.indexOf("ULPFEC"),o=Z.matchPrefix(e,"a=ssrc:").map(e=>Z.parseSsrcMedia(e)).filter(e=>"cname"===e.attribute),a=o.length>0&&o[0].ssrc,c=Z.matchPrefix(e,"a=ssrc-group:FID").map(e=>e.substring(17).split(" ").map(e=>parseInt(e,10)));c.length>0&&c[0].length>1&&c[0][0]===a&&(t=c[0][1]),r.codecs.forEach(e=>{if("RTX"===e.name.toUpperCase()&&e.parameters.apt){let r={ssrc:a,codecPayloadType:parseInt(e.parameters.apt,10)};a&&t&&(r.rtx={ssrc:t}),n.push(r),i&&((r=JSON.parse(JSON.stringify(r))).fec={ssrc:a,mechanism:s?"red+ulpfec":"red"},n.push(r))}}),0===n.length&&a&&n.push({ssrc:a});let p=Z.matchPrefix(e,"b=");return p.length&&(p=0===p[0].indexOf("b=TIAS:")?parseInt(p[0].substring(7),10):0===p[0].indexOf("b=AS:")?950*parseInt(p[0].substring(5),10)-16e3:void 0,n.forEach(e=>{e.maxBitrate=p})),n},Z.parseRtcpParameters=function(e){let t={},n=Z.matchPrefix(e,"a=ssrc:").map(e=>Z.parseSsrcMedia(e)).filter(e=>"cname"===e.attribute)[0];n&&(t.cname=n.value,t.ssrc=n.ssrc);let r=Z.matchPrefix(e,"a=rtcp-rsize");return t.reducedSize=r.length>0,t.compound=0===r.length,t.mux=Z.matchPrefix(e,"a=rtcp-mux").length>0,t},Z.writeRtcpParameters=function(e){let t="";return e.reducedSize&&(t+="a=rtcp-rsize\r\n"),e.mux&&(t+="a=rtcp-mux\r\n"),void 0!==e.ssrc&&e.cname&&(t+="a=ssrc:"+e.ssrc+" cname:"+e.cname+"\r\n"),t},Z.parseMsid=function(e){let t,n=Z.matchPrefix(e,"a=msid:");if(1===n.length)return{stream:(t=n[0].substring(7).split(" "))[0],track:t[1]};let r=Z.matchPrefix(e,"a=ssrc:").map(e=>Z.parseSsrcMedia(e)).filter(e=>"msid"===e.attribute);if(r.length>0)return{stream:(t=r[0].value.split(" "))[0],track:t[1]}},Z.parseSctpDescription=function(e){let t,n=Z.parseMLine(e),r=Z.matchPrefix(e,"a=max-message-size:");r.length>0&&(t=parseInt(r[0].substring(19),10)),isNaN(t)&&(t=65536);let i=Z.matchPrefix(e,"a=sctp-port:");if(i.length>0)return{port:parseInt(i[0].substring(12),10),protocol:n.fmt,maxMessageSize:t};let s=Z.matchPrefix(e,"a=sctpmap:");if(s.length>0){let e=s[0].substring(10).split(" ");return{port:parseInt(e[0],10),protocol:e[1],maxMessageSize:t}}},Z.writeSctpDescription=function(e,t){let n=[];return n="DTLS/SCTP"!==e.protocol?["m="+e.kind+" 9 "+e.protocol+" "+t.protocol+"\r\n","c=IN IP4 0.0.0.0\r\n","a=sctp-port:"+t.port+"\r\n"]:["m="+e.kind+" 9 "+e.protocol+" "+t.port+"\r\n","c=IN IP4 0.0.0.0\r\n","a=sctpmap:"+t.port+" "+t.protocol+" 65535\r\n"],void 0!==t.maxMessageSize&&n.push("a=max-message-size:"+t.maxMessageSize+"\r\n"),n.join("")},Z.generateSessionId=function(){return Math.random().toString().substr(2,22)},Z.writeSessionBoilerplate=function(e,t,n){return"v=0\r\no="+(n||"thisisadapterortc")+" "+(e||Z.generateSessionId())+" "+(void 0!==t?t:2)+" IN IP4 127.0.0.1\r\ns=-\r\nt=0 0\r\n"},Z.getDirection=function(e,t){let n=Z.splitLines(e);for(let e=0;e<n.length;e++)switch(n[e]){case"a=sendrecv":case"a=sendonly":case"a=recvonly":case"a=inactive":return n[e].substring(2)}return t?Z.getDirection(t):"sendrecv"},Z.getKind=function(e){return Z.splitLines(e)[0].split(" ")[0].substring(2)},Z.isRejected=function(e){return"0"===e.split(" ",2)[1]},Z.parseMLine=function(e){let t=Z.splitLines(e)[0].substring(2).split(" ");return{kind:t[0],port:parseInt(t[1],10),protocol:t[2],fmt:t.slice(3).join(" ")}},Z.parseOLine=function(e){let t=Z.matchPrefix(e,"o=")[0].substring(2).split(" ");return{username:t[0],sessionId:t[1],sessionVersion:parseInt(t[2],10),netType:t[3],addressType:t[4],address:t[5]}},Z.isValidSDP=function(e){if("string"!=typeof e||0===e.length)return!1;let t=Z.splitLines(e);for(let e=0;e<t.length;e++)if(t[e].length<2||"="!==t[e].charAt(1))return!1;return!0},q=Z;let ec=function({window:e}={},t={shimChrome:!0,shimFirefox:!0,shimSafari:!0}){let n=function(e){let t={browser:null,version:null};if(void 0===e||!e.navigator||!e.navigator.userAgent)return t.browser="Not a browser.",t;let{navigator:n}=e;if(n.userAgentData&&n.userAgentData.brands){let e=n.userAgentData.brands.find(e=>"Chromium"===e.brand);if(e)return{browser:"chrome",version:parseInt(e.version,10)}}return n.mozGetUserMedia?(t.browser="firefox",t.version=d(n.userAgent,/Firefox\/(\d+)\./,1)):n.webkitGetUserMedia||!1===e.isSecureContext&&e.webkitRTCPeerConnection?(t.browser="chrome",t.version=d(n.userAgent,/Chrom(e|ium)\/(\d+)\./,2)):e.RTCPeerConnection&&n.userAgent.match(/AppleWebKit\/(\d+)\./)?(t.browser="safari",t.version=d(n.userAgent,/AppleWebKit\/(\d+)\./,1),t.supportsUnifiedPlan=e.RTCRtpTransceiver&&"currentDirection"in e.RTCRtpTransceiver.prototype):t.browser="Not a supported browser.",t}(e),r={browserDetails:n,commonShim:Q,extractVersion:d,disableLog:h,disableWarnings:u,sdp:q};switch(n.browser){case"chrome":if(!y||!y.shimPeerConnection||!t.shimChrome){f("Chrome shim is not included in this adapter release.");break}if(null===n.version){f("Chrome shim can not determine version, not shimming.");break}f("adapter.js shimming chrome."),r.browserShim=y,eo(e,n),ea(e,n),y.shimGetUserMedia(e,n),y.shimMediaStream(e,n),y.shimPeerConnection(e,n),y.shimOnTrack(e,n),y.shimAddTrackRemoveTrack(e,n),y.shimGetSendersWithDtmf(e,n),y.shimSenderReceiverGetStats(e,n),y.fixNegotiationNeeded(e,n),ee(e,n),et(e,n),ei(e,n),en(e,n),er(e,n),es(e,n);break;case"firefox":if(!E||!E.shimPeerConnection||!t.shimFirefox){f("Firefox shim is not included in this adapter release.");break}f("adapter.js shimming firefox."),r.browserShim=E,eo(e,n),ea(e,n),E.shimGetUserMedia(e,n),E.shimPeerConnection(e,n),E.shimOnTrack(e,n),E.shimRemoveStream(e,n),E.shimSenderGetStats(e,n),E.shimReceiverGetStats(e,n),E.shimRTCDataChannel(e,n),E.shimAddTransceiver(e,n),E.shimGetParameters(e,n),E.shimCreateOffer(e,n),E.shimCreateAnswer(e,n),ee(e,n),ei(e,n),en(e,n),er(e,n);break;case"safari":if(!z||!t.shimSafari){f("Safari shim is not included in this adapter release.");break}f("adapter.js shimming safari."),r.browserShim=z,eo(e,n),ea(e,n),z.shimRTCIceServerUrls(e,n),z.shimCreateOfferLegacy(e,n),z.shimCallbacksAPI(e,n),z.shimLocalStreamsAPI(e,n),z.shimRemoteStreamsAPI(e,n),z.shimTrackEventTransceiver(e,n),z.shimGetUserMedia(e,n),z.shimAudioContext(e,n),ee(e,n),et(e,n),en(e,n),er(e,n),es(e,n);break;default:f("Unsupported browser!")}return r}({window:"undefined"==typeof window?void 0:window}),ep=ec.default||ec,ed=new class{isWebRTCSupported(){return"undefined"!=typeof RTCPeerConnection}isBrowserSupported(){let e=this.getBrowser(),t=this.getVersion();return!!this.supportedBrowsers.includes(e)&&("chrome"===e?t>=this.minChromeVersion:"firefox"===e?t>=this.minFirefoxVersion:"safari"===e&&!this.isIOS&&t>=this.minSafariVersion)}getBrowser(){return ep.browserDetails.browser}getVersion(){return ep.browserDetails.version||0}isUnifiedPlanSupported(){let e,t=this.getBrowser(),n=ep.browserDetails.version||0;if("chrome"===t&&n<this.minChromeVersion)return!1;if("firefox"===t&&n>=this.minFirefoxVersion)return!0;if(!window.RTCRtpTransceiver||!("currentDirection"in RTCRtpTransceiver.prototype))return!1;let r=!1;try{(e=new RTCPeerConnection).addTransceiver("audio"),r=!0}catch(e){}finally{e&&e.close()}return r}toString(){return`Supports:
    browser:${this.getBrowser()}
    version:${this.getVersion()}
    isIOS:${this.isIOS}
    isWebRTCSupported:${this.isWebRTCSupported()}
    isBrowserSupported:${this.isBrowserSupported()}
    isUnifiedPlanSupported:${this.isUnifiedPlanSupported()}`}constructor(){this.isIOS="undefined"!=typeof navigator&&["iPad","iPhone","iPod"].includes(navigator.platform),this.supportedBrowsers=["firefox","chrome","safari"],this.minFirefoxVersion=59,this.minChromeVersion=72,this.minSafariVersion=605}},el=e=>!e||/^[A-Za-z0-9]+(?:[ _-][A-Za-z0-9]+)*$/.test(e),eh=()=>Math.random().toString(36).slice(2),eu={iceServers:[],sdpSemantics:"unified-plan"},ef=new class extends n{noop(){}blobToArrayBuffer(e,t){let n=new FileReader;return n.onload=function(e){e.target&&t(e.target.result)},n.readAsArrayBuffer(e),n}binaryStringToArrayBuffer(e){let t=new Uint8Array(e.length);for(let n=0;n<e.length;n++)t[n]=255&e.charCodeAt(n);return t.buffer}isSecure(){return"https:"===location.protocol}constructor(...e){super(...e),this.CLOUD_HOST="0.peerjs.com",this.CLOUD_PORT=443,this.chunkedBrowsers={Chrome:1,chrome:1},this.defaultConfig=eu,this.browser=ed.getBrowser(),this.browserVersion=ed.getVersion(),this.pack=s,this.unpack=i,this.supports=function(){let e,t={browser:ed.isBrowserSupported(),webRTC:ed.isWebRTCSupported(),audioVideo:!1,data:!1,binaryBlob:!1,reliable:!1};if(!t.webRTC)return t;try{let n;e=new RTCPeerConnection(eu),t.audioVideo=!0;try{n=e.createDataChannel("_PEERJSTEST",{ordered:!0}),t.data=!0,t.reliable=!!n.ordered;try{n.binaryType="blob",t.binaryBlob=!ed.isIOS}catch(e){}}catch(e){}finally{n&&n.close()}}catch(e){}finally{e&&e.close()}return t}(),this.validateId=el,this.randomToken=eh}};"use strict";var em=new class{get logLevel(){return this._logLevel}set logLevel(e){this._logLevel=e}log(...e){this._logLevel>=3&&this._print(3,...e)}warn(...e){this._logLevel>=2&&this._print(2,...e)}error(...e){this._logLevel>=1&&this._print(1,...e)}setLogFunction(e){this._print=e}_print(e,...t){let n=["PeerJS: ",...t];for(let e in n)n[e]instanceof Error&&(n[e]="("+n[e].name+") "+n[e].message);e>=3?console.log(...n):e>=2?console.warn("WARNING",...n):e>=1&&console.error("ERROR",...n)}constructor(){this._logLevel=0}},e_={},eg=Object.prototype.hasOwnProperty,ey="~";function eC(){}function ev(e,t,n){this.fn=e,this.context=t,this.once=n||!1}function eb(e,t,n,r,i){if("function"!=typeof n)throw TypeError("The listener must be a function");var s=new ev(n,r||e,i),o=ey?ey+t:t;return e._events[o]?e._events[o].fn?e._events[o]=[e._events[o],s]:e._events[o].push(s):(e._events[o]=s,e._eventsCount++),e}function eT(e,t){0==--e._eventsCount?e._events=new eC:delete e._events[t]}function eS(){this._events=new eC,this._eventsCount=0}Object.create&&(eC.prototype=Object.create(null),new eC().__proto__||(ey=!1)),eS.prototype.eventNames=function(){var e,t,n=[];if(0===this._eventsCount)return n;for(t in e=this._events)eg.call(e,t)&&n.push(ey?t.slice(1):t);return Object.getOwnPropertySymbols?n.concat(Object.getOwnPropertySymbols(e)):n},eS.prototype.listeners=function(e){var t=ey?ey+e:e,n=this._events[t];if(!n)return[];if(n.fn)return[n.fn];for(var r=0,i=n.length,s=Array(i);r<i;r++)s[r]=n[r].fn;return s},eS.prototype.listenerCount=function(e){var t=ey?ey+e:e,n=this._events[t];return n?n.fn?1:n.length:0},eS.prototype.emit=function(e,t,n,r,i,s){var o=ey?ey+e:e;if(!this._events[o])return!1;var a,c,p=this._events[o],d=arguments.length;if(p.fn){switch(p.once&&this.removeListener(e,p.fn,void 0,!0),d){case 1:return p.fn.call(p.context),!0;case 2:return p.fn.call(p.context,t),!0;case 3:return p.fn.call(p.context,t,n),!0;case 4:return p.fn.call(p.context,t,n,r),!0;case 5:return p.fn.call(p.context,t,n,r,i),!0;case 6:return p.fn.call(p.context,t,n,r,i,s),!0}for(c=1,a=Array(d-1);c<d;c++)a[c-1]=arguments[c];p.fn.apply(p.context,a)}else{var l,h=p.length;for(c=0;c<h;c++)switch(p[c].once&&this.removeListener(e,p[c].fn,void 0,!0),d){case 1:p[c].fn.call(p[c].context);break;case 2:p[c].fn.call(p[c].context,t);break;case 3:p[c].fn.call(p[c].context,t,n);break;case 4:p[c].fn.call(p[c].context,t,n,r);break;default:if(!a)for(l=1,a=Array(d-1);l<d;l++)a[l-1]=arguments[l];p[c].fn.apply(p[c].context,a)}}return!0},eS.prototype.on=function(e,t,n){return eb(this,e,t,n,!1)},eS.prototype.once=function(e,t,n){return eb(this,e,t,n,!0)},eS.prototype.removeListener=function(e,t,n,r){var i=ey?ey+e:e;if(!this._events[i])return this;if(!t)return eT(this,i),this;var s=this._events[i];if(s.fn)s.fn!==t||r&&!s.once||n&&s.context!==n||eT(this,i);else{for(var o=0,a=[],c=s.length;o<c;o++)(s[o].fn!==t||r&&!s[o].once||n&&s[o].context!==n)&&a.push(s[o]);a.length?this._events[i]=1===a.length?a[0]:a:eT(this,i)}return this},eS.prototype.removeAllListeners=function(e){var t;return e?(t=ey?ey+e:e,this._events[t]&&eT(this,t)):(this._events=new eC,this._eventsCount=0),this},eS.prototype.off=eS.prototype.removeListener,eS.prototype.addListener=eS.prototype.on,eS.prefixed=ey,eS.EventEmitter=eS,e_=eS;var ek=function(e){return e.Data="data",e.Media="media",e}({}),eR=function(e){return e.BrowserIncompatible="browser-incompatible",e.Disconnected="disconnected",e.InvalidID="invalid-id",e.InvalidKey="invalid-key",e.Network="network",e.PeerUnavailable="peer-unavailable",e.SslUnavailable="ssl-unavailable",e.ServerError="server-error",e.SocketError="socket-error",e.SocketClosed="socket-closed",e.UnavailableID="unavailable-id",e.WebRTC="webrtc",e}({}),eP=function(e){return e.NegotiationFailed="negotiation-failed",e.ConnectionClosed="connection-closed",e}({}),ew=function(e){return e.NotOpenYet="not-open-yet",e.MessageToBig="message-too-big",e}({}),eE=function(e){return e.Binary="binary",e.BinaryUTF8="binary-utf8",e.JSON="json",e.None="raw",e}({}),ex=function(e){return e.Message="message",e.Disconnected="disconnected",e.Error="error",e.Close="close",e}({}),eD=function(e){return e.Heartbeat="HEARTBEAT",e.Candidate="CANDIDATE",e.Offer="OFFER",e.Answer="ANSWER",e.Open="OPEN",e.Error="ERROR",e.IdTaken="ID-TAKEN",e.InvalidKey="INVALID-KEY",e.Leave="LEAVE",e.Expire="EXPIRE",e}({});let eI="1.5.5";class eM extends e_.EventEmitter{start(e,t){this._id=e;let n=`${this._baseUrl}&id=${e}&token=${t}`;!this._socket&&this._disconnected&&(this._socket=new WebSocket(n+"&version="+eI),this._disconnected=!1,this._socket.onmessage=e=>{let t;try{t=JSON.parse(e.data),em.log("Server message received:",t)}catch(t){em.log("Invalid server message",e.data);return}this.emit(ex.Message,t)},this._socket.onclose=e=>{this._disconnected||(em.log("Socket closed.",e),this._cleanup(),this._disconnected=!0,this.emit(ex.Disconnected))},this._socket.onopen=()=>{this._disconnected||(this._sendQueuedMessages(),em.log("Socket open"),this._scheduleHeartbeat())})}_scheduleHeartbeat(){this._wsPingTimer=setTimeout(()=>{this._sendHeartbeat()},this.pingInterval)}_sendHeartbeat(){if(!this._wsOpen())return void em.log("Cannot send heartbeat, because socket closed");let e=JSON.stringify({type:eD.Heartbeat});this._socket.send(e),this._scheduleHeartbeat()}_wsOpen(){return!!this._socket&&1===this._socket.readyState}_sendQueuedMessages(){let e=[...this._messagesQueue];for(let t of(this._messagesQueue=[],e))this.send(t)}send(e){if(this._disconnected)return;if(!this._id)return void this._messagesQueue.push(e);if(!e.type)return void this.emit(ex.Error,"Invalid message");if(!this._wsOpen())return;let t=JSON.stringify(e);this._socket.send(t)}close(){this._disconnected||(this._cleanup(),this._disconnected=!0)}_cleanup(){this._socket&&(this._socket.onopen=this._socket.onmessage=this._socket.onclose=null,this._socket.close(),this._socket=void 0),clearTimeout(this._wsPingTimer)}constructor(e,t,n,r,i,s=5e3){super(),this.pingInterval=s,this._disconnected=!0,this._messagesQueue=[],this._baseUrl=(e?"wss://":"ws://")+t+":"+n+r+"peerjs?key="+i}}class eO{startConnection(e){let t=this._startPeerConnection();if(this.connection.peerConnection=t,this.connection.type===ek.Media&&e._stream&&this._addTracksToConnection(e._stream,t),e.originator){let n=this.connection,r={ordered:!!e.reliable},i=t.createDataChannel(n.label,r);n._initializeDataChannel(i),this._makeOffer()}else this.handleSDP("OFFER",e.sdp)}_startPeerConnection(){em.log("Creating RTCPeerConnection.");let e=new RTCPeerConnection(this.connection.provider.options.config);return this._setupListeners(e),e}_setupListeners(e){let t=this.connection.peer,n=this.connection.connectionId,r=this.connection.type,i=this.connection.provider;em.log("Listening for ICE candidates."),e.onicecandidate=e=>{e.candidate&&e.candidate.candidate&&(em.log(`Received ICE candidates for ${t}:`,e.candidate),i.socket.send({type:eD.Candidate,payload:{candidate:e.candidate,type:r,connectionId:n},dst:t}))},e.oniceconnectionstatechange=()=>{switch(e.iceConnectionState){case"failed":em.log("iceConnectionState is failed, closing connections to "+t),this.connection.emitError(eP.NegotiationFailed,"Negotiation of connection to "+t+" failed."),this.connection.close();break;case"closed":em.log("iceConnectionState is closed, closing connections to "+t),this.connection.emitError(eP.ConnectionClosed,"Connection to "+t+" closed."),this.connection.close();break;case"disconnected":em.log("iceConnectionState changed to disconnected on the connection with "+t);break;case"completed":e.onicecandidate=()=>{}}this.connection.emit("iceStateChanged",e.iceConnectionState)},em.log("Listening for data channel"),e.ondatachannel=e=>{em.log("Received data channel");let r=e.channel;i.getConnection(t,n)._initializeDataChannel(r)},em.log("Listening for remote stream"),e.ontrack=e=>{em.log("Received remote stream");let r=e.streams[0],s=i.getConnection(t,n);s.type===ek.Media&&this._addStreamToMediaConnection(r,s)}}cleanup(){em.log("Cleaning up PeerConnection to "+this.connection.peer);let e=this.connection.peerConnection;if(!e)return;this.connection.peerConnection=null,e.onicecandidate=e.oniceconnectionstatechange=e.ondatachannel=e.ontrack=()=>{};let t="closed"!==e.signalingState,n=!1,r=this.connection.dataChannel;r&&(n=!!r.readyState&&"closed"!==r.readyState),(t||n)&&e.close()}async _makeOffer(){let e=this.connection.peerConnection,t=this.connection.provider;try{let n=await e.createOffer(this.connection.options.constraints);em.log("Created offer."),this.connection.options.sdpTransform&&"function"==typeof this.connection.options.sdpTransform&&(n.sdp=this.connection.options.sdpTransform(n.sdp)||n.sdp);try{await e.setLocalDescription(n),em.log("Set localDescription:",n,`for:${this.connection.peer}`);let r={sdp:n,type:this.connection.type,connectionId:this.connection.connectionId,metadata:this.connection.metadata};if(this.connection.type===ek.Data){let e=this.connection;r={...r,label:e.label,reliable:e.reliable,serialization:e.serialization}}t.socket.send({type:eD.Offer,payload:r,dst:this.connection.peer})}catch(e){"OperationError: Failed to set local offer sdp: Called in wrong state: kHaveRemoteOffer"!=e&&(t.emitError(eR.WebRTC,e),em.log("Failed to setLocalDescription, ",e))}}catch(e){t.emitError(eR.WebRTC,e),em.log("Failed to createOffer, ",e)}}async _makeAnswer(){let e=this.connection.peerConnection,t=this.connection.provider;try{let n=await e.createAnswer();em.log("Created answer."),this.connection.options.sdpTransform&&"function"==typeof this.connection.options.sdpTransform&&(n.sdp=this.connection.options.sdpTransform(n.sdp)||n.sdp);try{await e.setLocalDescription(n),em.log("Set localDescription:",n,`for:${this.connection.peer}`),t.socket.send({type:eD.Answer,payload:{sdp:n,type:this.connection.type,connectionId:this.connection.connectionId},dst:this.connection.peer})}catch(e){t.emitError(eR.WebRTC,e),em.log("Failed to setLocalDescription, ",e)}}catch(e){t.emitError(eR.WebRTC,e),em.log("Failed to create answer, ",e)}}async handleSDP(e,t){t=new RTCSessionDescription(t);let n=this.connection.peerConnection,r=this.connection.provider;em.log("Setting remote description",t);try{await n.setRemoteDescription(t),em.log(`Set remoteDescription:${e} for:${this.connection.peer}`),"OFFER"===e&&await this._makeAnswer()}catch(e){r.emitError(eR.WebRTC,e),em.log("Failed to setRemoteDescription, ",e)}}async handleCandidate(e){em.log("handleCandidate:",e);try{await this.connection.peerConnection.addIceCandidate(e),em.log(`Added ICE candidate for:${this.connection.peer}`)}catch(e){this.connection.provider.emitError(eR.WebRTC,e),em.log("Failed to handleCandidate, ",e)}}_addTracksToConnection(e,t){if(em.log(`add tracks from stream ${e.id} to peer connection`),!t.addTrack)return em.error("Your browser does't support RTCPeerConnection#addTrack. Ignored.");e.getTracks().forEach(n=>{t.addTrack(n,e)})}_addStreamToMediaConnection(e,t){em.log(`add stream ${e.id} to media connection ${t.connectionId}`),t.addStream(e)}constructor(e){this.connection=e}}class eL extends e_.EventEmitter{emitError(e,t){em.error("Error:",t),this.emit("error",new eA(`${e}`,t))}}class eA extends Error{constructor(e,t){"string"==typeof t?super(t):(super(),Object.assign(this,t)),this.type=e}}class ej extends eL{get open(){return this._open}constructor(e,t,n){super(),this.peer=e,this.provider=t,this.options=n,this._open=!1,this.metadata=n.metadata}}class eB extends ej{get type(){return ek.Media}get localStream(){return this._localStream}get remoteStream(){return this._remoteStream}_initializeDataChannel(e){this.dataChannel=e,this.dataChannel.onopen=()=>{em.log(`DC#${this.connectionId} dc connection success`),this.emit("willCloseOnRemote")},this.dataChannel.onclose=()=>{em.log(`DC#${this.connectionId} dc closed for:`,this.peer),this.close()}}addStream(e){em.log("Receiving stream",e),this._remoteStream=e,super.emit("stream",e)}handleMessage(e){let t=e.type,n=e.payload;switch(e.type){case eD.Answer:this._negotiator.handleSDP(t,n.sdp),this._open=!0;break;case eD.Candidate:this._negotiator.handleCandidate(n.candidate);break;default:em.warn(`Unrecognized message type:${t} from peer:${this.peer}`)}}answer(e,t={}){if(this._localStream)return void em.warn("Local stream already exists on this MediaConnection. Are you answering a call twice?");for(let n of(this._localStream=e,t&&t.sdpTransform&&(this.options.sdpTransform=t.sdpTransform),this._negotiator.startConnection({...this.options._payload,_stream:e}),this.provider._getMessages(this.connectionId)))this.handleMessage(n);this._open=!0}close(){this._negotiator&&(this._negotiator.cleanup(),this._negotiator=null),this._localStream=null,this._remoteStream=null,this.provider&&(this.provider._removeConnection(this),this.provider=null),this.options&&this.options._stream&&(this.options._stream=null),this.open&&(this._open=!1,super.emit("close"))}constructor(e,t,n){super(e,t,n),this._localStream=this.options._stream,this.connectionId=this.options.connectionId||eB.ID_PREFIX+ef.randomToken(),this._negotiator=new eO(this),this._localStream&&this._negotiator.startConnection({_stream:this._localStream,originator:!0})}}eB.ID_PREFIX="mc_";class eU{_buildRequest(e){let t=this._options.secure?"https":"http",{host:n,port:r,path:i,key:s}=this._options,o=new URL(`${t}://${n}:${r}${i}${s}/${e}`);return o.searchParams.set("ts",`${Date.now()}${Math.random()}`),o.searchParams.set("version",eI),fetch(o.href,{referrerPolicy:this._options.referrerPolicy})}async retrieveId(){try{let e=await this._buildRequest("id");if(200!==e.status)throw Error(`Error. Status:${e.status}`);return e.text()}catch(t){em.error("Error retrieving ID",t);let e="";throw"/"===this._options.path&&this._options.host!==ef.CLOUD_HOST&&(e=" If you passed in a `path` to your self-hosted PeerServer, you'll also need to pass in that same path when creating a new Peer."),Error("Could not get an ID from the server."+e)}}async listAllPeers(){try{let e=await this._buildRequest("peers");if(200!==e.status){if(401===e.status){let e="";throw e=this._options.host===ef.CLOUD_HOST?"It looks like you're using the cloud server. You can email team@peerjs.com to enable peer listing for your API key.":"You need to enable `allow_discovery` on your self-hosted PeerServer to use this feature.",Error("It doesn't look like you have permission to list peers IDs. "+e)}throw Error(`Error. Status:${e.status}`)}return e.json()}catch(e){throw em.error("Error retrieving list peers",e),Error("Could not get list peers from the server."+e)}}constructor(e){this._options=e}}class eF extends ej{get type(){return ek.Data}_initializeDataChannel(e){this.dataChannel=e,this.dataChannel.onopen=()=>{em.log(`DC#${this.connectionId} dc connection success`),this._open=!0,this.emit("open")},this.dataChannel.onmessage=e=>{em.log(`DC#${this.connectionId} dc onmessage:`,e.data)},this.dataChannel.onclose=()=>{em.log(`DC#${this.connectionId} dc closed for:`,this.peer),this.close()}}close(e){if(e?.flush)return void this.send({__peerData:{type:"close"}});this._negotiator&&(this._negotiator.cleanup(),this._negotiator=null),this.provider&&(this.provider._removeConnection(this),this.provider=null),this.dataChannel&&(this.dataChannel.onopen=null,this.dataChannel.onmessage=null,this.dataChannel.onclose=null,this.dataChannel=null),this.open&&(this._open=!1,super.emit("close"))}send(e,t=!1){return this.open?this._send(e,t):void this.emitError(ew.NotOpenYet,"Connection is not open. You should listen for the `open` event before sending messages.")}async handleMessage(e){let t=e.payload;switch(e.type){case eD.Answer:await this._negotiator.handleSDP(e.type,t.sdp);break;case eD.Candidate:await this._negotiator.handleCandidate(t.candidate);break;default:em.warn("Unrecognized message type:",e.type,"from peer:",this.peer)}}constructor(e,t,n){super(e,t,n),this.connectionId=this.options.connectionId||eF.ID_PREFIX+eh(),this.label=this.options.label||this.connectionId,this.reliable=!!this.options.reliable,this._negotiator=new eO(this),this._negotiator.startConnection(this.options._payload||{originator:!0,reliable:this.reliable})}}eF.ID_PREFIX="dc_",eF.MAX_BUFFERED_AMOUNT=8388608;class eN extends eF{get bufferSize(){return this._bufferSize}_initializeDataChannel(e){super._initializeDataChannel(e),this.dataChannel.binaryType="arraybuffer",this.dataChannel.addEventListener("message",e=>this._handleDataMessage(e))}_bufferedSend(e){(this._buffering||!this._trySend(e))&&(this._buffer.push(e),this._bufferSize=this._buffer.length)}_trySend(e){if(!this.open)return!1;if(this.dataChannel.bufferedAmount>eF.MAX_BUFFERED_AMOUNT)return this._buffering=!0,setTimeout(()=>{this._buffering=!1,this._tryBuffer()},50),!1;try{this.dataChannel.send(e)}catch(e){return em.error(`DC#:${this.connectionId} Error when sending:`,e),this._buffering=!0,this.close(),!1}return!0}_tryBuffer(){if(!this.open||0===this._buffer.length)return;let e=this._buffer[0];this._trySend(e)&&(this._buffer.shift(),this._bufferSize=this._buffer.length,this._tryBuffer())}close(e){if(e?.flush)return void this.send({__peerData:{type:"close"}});this._buffer=[],this._bufferSize=0,super.close()}constructor(...e){super(...e),this._buffer=[],this._bufferSize=0,this._buffering=!1}}class ez extends eN{close(e){super.close(e),this._chunkedData={}}_handleDataMessage({data:e}){let t=i(e),n=t.__peerData;if(n)return"close"===n.type?void this.close():void this._handleChunk(t);this.emit("data",t)}_handleChunk(e){let t=e.__peerData,n=this._chunkedData[t]||{data:[],count:0,total:e.total};if(n.data[e.n]=new Uint8Array(e.data),n.count++,this._chunkedData[t]=n,n.total===n.count){delete this._chunkedData[t];let e=function(e){let t=0;for(let n of e)t+=n.byteLength;let n=new Uint8Array(t),r=0;for(let t of e)n.set(t,r),r+=t.byteLength;return n}(n.data);this._handleDataMessage({data:e})}}_send(e,t){let n=s(e);return n instanceof Promise?this._send_blob(n):!t&&n.byteLength>this.chunker.chunkedMTU?void this._sendChunks(n):void this._bufferedSend(n)}async _send_blob(e){let t=await e;if(t.byteLength>this.chunker.chunkedMTU)return void this._sendChunks(t);this._bufferedSend(t)}_sendChunks(e){let t=this.chunker.chunk(e);for(let e of(em.log(`DC#${this.connectionId} Try to send ${t.length} chunks...`),t))this.send(e,!0)}constructor(e,t,r){super(e,t,r),this.chunker=new n,this.serialization=eE.Binary,this._chunkedData={}}}class e$ extends eN{_handleDataMessage({data:e}){super.emit("data",e)}_send(e,t){this._bufferedSend(e)}constructor(...e){super(...e),this.serialization=eE.None}}class eV extends eN{_handleDataMessage({data:e}){let t=this.parse(this.decoder.decode(e)),n=t.__peerData;if(n&&"close"===n.type)return void this.close();this.emit("data",t)}_send(e,t){let n=this.encoder.encode(this.stringify(e));if(n.byteLength>=ef.chunkedMTU)return void this.emitError(ew.MessageToBig,"Message too big for JSON channel");this._bufferedSend(n)}constructor(...e){super(...e),this.serialization=eE.JSON,this.encoder=new TextEncoder,this.decoder=new TextDecoder,this.stringify=JSON.stringify,this.parse=JSON.parse}}class eG extends eL{get id(){return this._id}get options(){return this._options}get open(){return this._open}get socket(){return this._socket}get connections(){let e=Object.create(null);for(let[t,n]of this._connections)e[t]=n;return e}get destroyed(){return this._destroyed}get disconnected(){return this._disconnected}_createServerConnection(){let e=new eM(this._options.secure,this._options.host,this._options.port,this._options.path,this._options.key,this._options.pingInterval);return e.on(ex.Message,e=>{this._handleMessage(e)}),e.on(ex.Error,e=>{this._abort(eR.SocketError,e)}),e.on(ex.Disconnected,()=>{this.disconnected||(this.emitError(eR.Network,"Lost connection to server."),this.disconnect())}),e.on(ex.Close,()=>{this.disconnected||this._abort(eR.SocketClosed,"Underlying socket is already closed.")}),e}_initialize(e){this._id=e,this.socket.start(e,this._options.token)}_handleMessage(e){let t=e.type,n=e.payload,r=e.src;switch(t){case eD.Open:this._lastServerId=this.id,this._open=!0,this.emit("open",this.id);break;case eD.Error:this._abort(eR.ServerError,n.msg);break;case eD.IdTaken:this._abort(eR.UnavailableID,`ID "${this.id}" is taken`);break;case eD.InvalidKey:this._abort(eR.InvalidKey,`API KEY "${this._options.key}" is invalid`);break;case eD.Leave:em.log(`Received leave message from ${r}`),this._cleanupPeer(r),this._connections.delete(r);break;case eD.Expire:this.emitError(eR.PeerUnavailable,`Could not connect to peer ${r}`);break;case eD.Offer:{let e=n.connectionId,t=this.getConnection(r,e);if(t&&(t.close(),em.warn(`Offer received for existing Connection ID:${e}`)),n.type===ek.Media){let i=new eB(r,this,{connectionId:e,_payload:n,metadata:n.metadata});t=i,this._addConnection(r,t),this.emit("call",i)}else{if(n.type!==ek.Data)return void em.warn(`Received malformed connection type:${n.type}`);let i=new this._serializers[n.serialization](r,this,{connectionId:e,_payload:n,metadata:n.metadata,label:n.label,serialization:n.serialization,reliable:n.reliable});t=i,this._addConnection(r,t),this.emit("connection",i)}for(let n of this._getMessages(e))t.handleMessage(n);break}default:{if(!n)return void em.warn(`You received a malformed message from ${r} of type ${t}`);let i=n.connectionId,s=this.getConnection(r,i);s&&s.peerConnection?s.handleMessage(e):i?this._storeMessage(i,e):em.warn("You received an unrecognized message:",e)}}}_storeMessage(e,t){this._lostMessages.has(e)||this._lostMessages.set(e,[]),this._lostMessages.get(e).push(t)}_getMessages(e){let t=this._lostMessages.get(e);return t?(this._lostMessages.delete(e),t):[]}connect(e,t={}){if(t={serialization:"default",...t},this.disconnected){em.warn("You cannot connect to a new Peer because you called .disconnect() on this Peer and ended your connection with the server. You can create a new Peer to reconnect, or call reconnect on this peer if you believe its ID to still be available."),this.emitError(eR.Disconnected,"Cannot connect to new Peer after disconnecting from server.");return}let n=new this._serializers[t.serialization](e,this,t);return this._addConnection(e,n),n}call(e,t,n={}){if(this.disconnected){em.warn("You cannot connect to a new Peer because you called .disconnect() on this Peer and ended your connection with the server. You can create a new Peer to reconnect."),this.emitError(eR.Disconnected,"Cannot connect to new Peer after disconnecting from server.");return}if(!t)return void em.error("To call a peer, you must provide a stream from your browser's `getUserMedia`.");let r=new eB(e,this,{...n,_stream:t});return this._addConnection(e,r),r}_addConnection(e,t){em.log(`add connection ${t.type}:${t.connectionId} to peerId:${e}`),this._connections.has(e)||this._connections.set(e,[]),this._connections.get(e).push(t)}_removeConnection(e){let t=this._connections.get(e.peer);if(t){let n=t.indexOf(e);-1!==n&&t.splice(n,1)}this._lostMessages.delete(e.connectionId)}getConnection(e,t){let n=this._connections.get(e);if(!n)return null;for(let e of n)if(e.connectionId===t)return e;return null}_delayedAbort(e,t){setTimeout(()=>{this._abort(e,t)},0)}_abort(e,t){em.error("Aborting!"),this.emitError(e,t),this._lastServerId?this.disconnect():this.destroy()}destroy(){this.destroyed||(em.log(`Destroy peer with ID:${this.id}`),this.disconnect(),this._cleanup(),this._destroyed=!0,this.emit("close"))}_cleanup(){for(let e of this._connections.keys())this._cleanupPeer(e),this._connections.delete(e);this.socket.removeAllListeners()}_cleanupPeer(e){let t=this._connections.get(e);if(t)for(let e of t)e.close()}disconnect(){if(this.disconnected)return;let e=this.id;em.log(`Disconnect peer with ID:${e}`),this._disconnected=!0,this._open=!1,this.socket.close(),this._lastServerId=e,this._id=null,this.emit("disconnected",e)}reconnect(){if(this.disconnected&&!this.destroyed)em.log(`Attempting reconnection to server with ID ${this._lastServerId}`),this._disconnected=!1,this._initialize(this._lastServerId);else if(this.destroyed)throw Error("This peer cannot reconnect to the server. It has already been destroyed.");else if(this.disconnected||this.open)throw Error(`Peer ${this.id} cannot reconnect because it is not disconnected from the server!`);else em.error("In a hurry? We're still trying to make the initial connection!")}listAllPeers(e=e=>{}){this._api.listAllPeers().then(t=>e(t)).catch(e=>this._abort(eR.ServerError,e))}constructor(e,t){let n;if(super(),this._serializers={raw:e$,json:eV,binary:ez,"binary-utf8":ez,default:ez},this._id=null,this._lastServerId=null,this._destroyed=!1,this._disconnected=!1,this._open=!1,this._connections=new Map,this._lostMessages=new Map,e&&e.constructor==Object?t=e:e&&(n=e.toString()),t={debug:0,host:ef.CLOUD_HOST,port:ef.CLOUD_PORT,path:"/",key:eG.DEFAULT_KEY,token:ef.randomToken(),config:ef.defaultConfig,referrerPolicy:"strict-origin-when-cross-origin",serializers:{},...t},this._options=t,this._serializers={...this._serializers,...this.options.serializers},"/"===this._options.host&&(this._options.host=window.location.hostname),this._options.path&&("/"!==this._options.path[0]&&(this._options.path="/"+this._options.path),"/"!==this._options.path[this._options.path.length-1]&&(this._options.path+="/")),void 0===this._options.secure&&this._options.host!==ef.CLOUD_HOST?this._options.secure=ef.isSecure():this._options.host==ef.CLOUD_HOST&&(this._options.secure=!0),this._options.logFunction&&em.setLogFunction(this._options.logFunction),em.logLevel=this._options.debug||0,this._api=new eU(t),this._socket=this._createServerConnection(),!ef.supports.audioVideo&&!ef.supports.data)return void this._delayedAbort(eR.BrowserIncompatible,"The current browser does not support WebRTC");if(n&&!ef.validateId(n))return void this._delayedAbort(eR.InvalidID,`ID "${n}" is invalid`);n?this._initialize(n):this._api.retrieveId().then(e=>this._initialize(e)).catch(e=>this._abort(eR.ServerError,e))}}eG.DEFAULT_KEY="peerjs",window.peerjs={Peer:eG,util:ef},window.Peer=eG})();
  }
  return window.peerjs.Peer;
}
// A room is temporary. Do not persist the pair code or create a transport
// on a normal visit. Two visible pages on one device can connect directly.
function pairId(){
  const digits=crypto.getRandomValues(new Uint8Array(16));
  return Array.from(digits,v=>v.toString(16).padStart(2,'0')).join('');
}
function newPin(){
  const u=new Uint16Array(1);
  do{crypto.getRandomValues(u)}while(u[0]>=60000);
  return String(u[0]%10000).padStart(4,'0');
}
class WindowLink{
  constructor(seat,code,notify,opened,receive,exit){
    this.seat=seat;this.code=code;this.id=pairId();
    this.opened=opened;this.notify=notify;this.receive=receive;this.exit=exit;
    this.ended=false;this.link='';this.peer='';this.timer=0;
    this.created=performance.now();this.seen=this.created;
  }
  start(){
    try{
      this.bc=new BroadcastChannel('wind-hills/v1/'+this.code);
      this.bc.onmessage=e=>this.direct(e.data);
    }catch{}
    if(this.seat)this.emit('seek');
    this.timer=setInterval(()=>{
      const now=performance.now();
      if(this.ended)return;
      if(this.link){
        if(now-this.seen>4350){this.exit('另一块屏幕已离开，已恢复单屏。');return;}
        this.send({k:'pulse',at:now});
        return;
      }
      const age=now-this.created;
      if(age>110000){this.exit('配对码已过期，请重新生成。');return;}
      if(this.seat)this.emit('seek');
      if(this.chosen&&now-this.chosenAt>2600)this.chosen=null;
      if(age>1050&&!this.tried){
        this.tried=true;
        this.discover();
      }
    },540);
  }
  emit(kind,to='',msg=null){
    if(!this.bc||this.ended)return;
    try{this.bc.postMessage({kind,to,from:this.id,seat:this.seat,msg});}catch{}
  }
  direct(m){
    if(!m||this.ended||this.link==='rtc'||m.seat!==1-this.seat||typeof m.from!=='string'||
       !/^[a-f0-9]{32}$/.test(m.from)||m.from===this.id||(m.to&&m.to!==this.id))return;
    if(this.link){
      if(m.from!==this.peer)return;
      if(!this.seat&&m.kind==='accept')this.emit('go',m.from);
      if(m.kind==='data'&&m.to===this.id)this.deliver(m.msg);
      return;
    }
    if(this.chosen&&this.chosen!==m.from)return;
    const choose=()=>{this.chosen=m.from;this.chosenAt=performance.now();};
    if(!this.seat&&m.kind==='seek'){choose();this.emit('offer',m.from);}
    else if(this.seat&&m.kind==='offer'&&m.to){choose();this.emit('accept',m.from);}
    else if(!this.seat&&m.kind==='accept'&&m.to&&m.from===this.chosen){
      this.emit('go',m.from);this.connect('bc',m.from);
    }else if(this.seat&&m.kind==='go'&&m.to&&m.from===this.chosen)this.connect('bc',m.from);
  }
  connect(link,peer){
    if(this.ended||this.link)return;
    this.link=link;this.peer=peer;this.seen=performance.now();
    if(link==='bc')this.closeRemote();
    else {this.bc?.close();this.bc=null;}
    this.opened(link);
  }
  deliver(msg){
    if(!msg||!this.link||this.ended||typeof msg!=='object')return;
    this.seen=performance.now();
    if(msg.k==='out'){this.exit('联动已断开，已恢复单屏。');return;}
    if(msg.k==='pulse'){
      if(Number.isFinite(msg.at))this.send({k:'echo',at:msg.at,there:performance.now()});
      return;
    }
    this.receive(msg);
  }
  send(msg){
    if(!this.link||this.ended)return;
    if(this.link==='bc')this.emit('data',this.peer,msg);
    if(this.link==='rtc'&&this.pipe?.readyState==='open'){
      if(this.pipe.bufferedAmount>24576&&msg.k==='picture')return;
      try{this.pipe.send(JSON.stringify(msg));}catch{}
    }
  }
  close(){
    if(this.ended)return;
    this.send({k:'out'});this.ended=true;clearInterval(this.timer);
    this.bc?.close();this.bc=null;this.closeRemote();
  }
  discover(){
    if(!window.RTCPeerConnection||!window.WebSocket){
      this.notify('此设备仅支持同一浏览器内的两个可见窗口。');return;
    }
    // Only the four-digit room, ephemeral peer ids and WebRTC handshake
    // reach the signaling server. The running scene stays on the two screens.
    const alias='wind-hills-v1-'+this.code,protocol='two-windows-v1';
    const active=()=>!this.ended&&!this.link&&this.agent===agent;
    const disconnected=()=>{
      if(this.ended||this.link)return;
      this.notify('跨浏览器连接暂时不可用，仍可在同一浏览器的两个窗口配对。');
      this.closeRemote();
    };
    let agent;
    try{
      const Client=pairingClient();
      agent=new Client(this.seat?'wind-view-'+this.id:alias,{
        config:{iceServers:[]},secure:true,debug:0,referrerPolicy:'no-referrer'
      });
      this.agent=agent;
    }catch{disconnected();return;}
    let attempts=0;
    const bind=c=>{
      if(!active()||this.remote||!c||c.label!==protocol||c.serialization!=='raw'||
         (this.seat?c.peer!==alias:!/^wind-view-[a-f0-9]{32}$/.test(c.peer))){
        c?.close();return;
      }
      this.remote=c;
      const failed=()=>{
        if(this.remote!==c||this.ended)return;
        if(this.link==='rtc'){this.exit('连接中断，已恢复单屏。');return;}
        this.remote=null;clearTimeout(this.handshake);
        try{c.close();}catch{}
        if(!active())return;
        if(!this.seat)this.notify('请让两块屏连接同一网络，并在右屏重新输入配对码。');
        else if(attempts<3)reconnect(900);
        else this.exit('未能建立直连。请检查两屏是否在同一网络，然后重试。');
      };
      this.handshake=setTimeout(failed,11500);
      c.on('error',failed);
      c.on('close',failed);
      c.on('open',()=>{
        if(!active()||c!==this.remote)return;
        this.pipe=c.dataChannel;
        if(this.seat)c.send('request-view');
      });
      c.on('data',raw=>{
        if(this.ended||c!==this.remote||typeof raw!=='string'||raw.length>2048)return;
        if(!this.link){
          if(!active()||raw!==(this.seat?'start-view':'request-view'))return;
          this.pipe=c.dataChannel;
          if(!this.seat)c.send('start-view');
          clearTimeout(this.handshake);clearTimeout(this.retry);
          this.connect('rtc',c.peer);
          // Drop the directory entry as soon as the second screen is here.
          // The secure peer channel stays up without further cloud requests.
          if(!agent.destroyed&&!agent.disconnected)agent.disconnect();
          return;
        }
        if(this.link!=='rtc')return;
        let msg;try{msg=JSON.parse(raw);}catch{return;}
        this.deliver(msg);
      });
    };
    const connect=()=>{
      if(!active()||this.remote)return;
      attempts++;
      try{bind(agent.connect(alias,{label:protocol,serialization:'raw',reliable:true}));}
      catch{disconnected();}
    };
    const reconnect=ms=>{clearTimeout(this.retry);this.retry=setTimeout(connect,ms);};
    agent.on('open',()=>{
      if(!active())return;
      if(this.seat)connect();
      else this.notify('准备好了，请让两块屏保持在前台。');
    });
    agent.on('connection',c=>{if(this.seat)c.close();else bind(c);});
    agent.on('call',c=>c.close());
    agent.on('error',e=>{
      if(!active())return;
      if(e.type==='unavailable-id'){
        this.exit('此码正在使用，请重新生成配对码。');return;
      }
      if(this.seat&&e.type==='peer-unavailable'){
        const c=this.remote;this.remote=null;clearTimeout(this.handshake);
        try{c?.close();}catch{}
        if(attempts>=4){this.exit('未找到左屏。请核对配对码，确认两屏都在前台。');return;}
        this.notify('正在寻找左屏，请核对配对码。');
        reconnect(1800);return;
      }
      disconnected();
    });
    agent.on('disconnected',()=>{if(active())disconnected();});
    this.notify('正在跨浏览器配对，请让两屏连接同一网络。');
  }
  closeRemote(){
    const agent=this.agent;this.agent=null;
    clearTimeout(this.retry);clearTimeout(this.handshake);
    this.pipe=null;this.remote=null;
    try{agent?.destroy();}catch{}
  }
}

// Independent single view by default. The first display owns the timeline
// and sound; a second display contributes a second, adjoining view frustum.
const meshKeys=['draft','quick','full'];
class JoinedScreens{
  constructor(){
    this.wire=null;this.linked=false;this.secondary=false;this.flip=false;
    this.width=0;this.shift=0;this.code='';this.stage='choose';
    this.frames=[];this.remoteRatio=0;this.remoteDetail=0;
    this.picture=null;this.level='';this.lastMetrics='';
  }
  setup(){
    const click=(id,fn)=>$(id).onclick=fn;
    click('leadPane',()=>this.dial(0,newPin()));
    click('followPane',()=>{this.code='';this.show('enter');});
    click('pairBack',()=>this.stop());
    click('pairGo',()=>{
      if(this.stage==='wait'&&!this.seat)this.dial(0,newPin());
      else if(this.code.length===4)this.dial(1,this.code);
    });
    click('turnPane',()=>{
      if(this.secondary)this.wire?.send({k:'turn'});
      else this.turn();
    });
    click('leavePair',()=>this.stop('已断开联动，恢复单屏。'));
    for(const n of ['1','2','3','4','5','6','7','8','9','clear','0','del']){
      const b=document.createElement('button');
      b.type='button';
      b.id=n==='del'?'eraseOne':n==='clear'?'eraseAll':'key'+n;
      if(n==='del'){b.setAttribute('aria-label','删除一位');b.innerHTML=smallIcon('erase');}
      else b.textContent=n==='clear'?'清空':n;
      b.onclick=()=>this.write(n);$('pinPad').append(b);
    }
    window.addEventListener('keydown',e=>{
      if(e.metaKey||e.altKey||e.ctrlKey||asking!=='pair'||this.stage!=='enter')return;
      if(/^\d$/.test(e.key)||['Backspace','Delete','Enter'].includes(e.key)){
        if(e.key==='Enter'&&e.target.tagName==='BUTTON'&&e.target.closest('#pinPad'))return;
        e.preventDefault();e.stopImmediatePropagation();
        if(e.key==='Enter'){if(this.code.length===4)this.dial(1,this.code);}
        else this.write(e.key==='Backspace'?'del':e.key==='Delete'?'clear':e.key);
      }
    },true);
    window.addEventListener('pagehide',()=>this.stop());
    document.addEventListener('visibilitychange',()=>{
      if(document.hidden&&this.wire)this.stop('离开画面后已恢复单屏。');
    });
    this.show('choose');
  }
  write(n){
    if(this.stage!=='enter')return;
    if(n==='clear')this.code='';
    else if(n==='del')this.code=this.code.slice(0,-1);
    else if(this.code.length<4)this.code+=n;
    this.digits();
  }
  digits(){
    [...$('showPin').children].forEach((b,i)=>{b.textContent=this.code[i]||'';});
    $('pairGo').disabled=this.stage==='enter'&&this.code.length!==4;
  }
  show(stage,msg=''){
    this.stage=stage;
    const on=stage==='live',pending=stage==='wait',guest=this.seat===1;
    $('pairButton').classList.toggle('live',on);
    $('photo').setAttribute('aria-label',on?'保存双屏全景':'保存画面');
    $('photo').dataset.tip=on?'保存双屏全景 · P':'保存画面 · P';
    $('pairButton').classList.toggle('waiting',pending);
    $('choosePane').hidden=stage!=='choose';
    $('linkedPane').hidden=!on;
    $('pairPosition').hidden=stage!=='choose'&&!on;
    $('codePane').hidden=!(pending||stage==='enter');
    $('pinPad').hidden=stage!=='enter';
    $('pairGo').hidden=pending&&guest;
    update('pairGo',pending?'换一个码':'开始联动');
    update('pairBack',pending?'取消配对':'返回');
    update('pairTag',on?'已联动':pending?(guest?'右屏连接中':'左屏等待中'):stage==='enter'?'右屏':'单屏');
    update('codeGuide',!pending?'输入左屏的四位配对码。':guest?'正在寻找左屏，请保持两屏都在前台。':'在另一块屏选择「我是右屏」，输入上方配对码。');
    update('pairProgress',pending?'请保持页面打开，配对码 110 秒内有效。':'');
    $('pairNotice').hidden=!msg;update('pairNotice',msg);
    if(!on)update('seatLabel','');
    $('pairButton').setAttribute('aria-label',on?'管理双屏联动':pending?'正在配对，查看配对码':'双屏联动');
    $('pair').scrollTop=0;
    this.digits();
  }
  dial(seat,code){
    if(!/^\d{4}$/.test(code)||!loaded||this.linked)return;
    this.wire?.close();this.seat=seat;this.code=code;
    this.show('wait');
    this.wire=new WindowLink(seat,code,
      text=>{if(this.stage==='wait')update('pairProgress',text);},
      kind=>this.begin(kind),m=>this.read(m),text=>this.stop(text));
    this.wire.start();
  }
  begin(kind){
    if(!loaded||lost||document.hidden){this.stop();return;}
    framing.flush();this.noFrame=false;
    this.linked=true;this.secondary=!!this.seat;this.flip=false;this.frames=[];
    this.picture=this.secondary?sim:new Journey();this.clock=null;this.rtt=Infinity;
    this.lastMetrics='';this.remoteRatio=painter.ar;this.remoteDetail=0;
    this.delay=kind==='bc'?38:54;this.lastSent=-Infinity;
    this.level='';this.lastRemote=0;this.peerHeight=0;this.triedAt=0;
    this.code='';this.show('live');
    const root=document.documentElement;
    root.classList.add('linked');root.classList.toggle('guest',this.secondary);
    this.layout();framing.connect();this.metrics(true);this.wire.send({k:'pulse',at:performance.now()});
    heldKeys.clear();sim.hold=null;
    if(this.secondary)score.listenFromHost(true);
    openPanel();hide(false);
    logStatus(this.secondary?'双屏已拼接　·　可在这里拖动和缩放':'双屏已拼接　·　行走和音乐由这里控制',2600);
  }
  stop(msg=''){
    const on=this.linked,guest=this.secondary;
    if(on)framing.flush();this.noFrame=false;
    this.wire?.close();this.wire=null;
    this.linked=this.secondary=this.flip=false;this.frames.length=0;
    this.picture=null;this.shift=this.width=0;this.level='';this.code='';
    const root=document.documentElement;root.classList.remove('linked','guest');delete root.dataset.pane;
    this.show('choose',on?'':msg);
    if(!on){if(msg&&asking!=='pair')logStatus(msg,3000);return;}
    framing.connect();
    if(guest){
      sim.aimAt=null;sim.draggingMap=false;sim.walkedFrom=null;
      weather.aim(weather.target,1.55);weather.until=22;
      score.listenFromHost(false);
    }
    if(painter&&!lost){
      panorama.update();painter.resize();cam.compose(painter.ar);
      if(painter.ground){painter.ground.landings=[];painter.ground.lastStep=[];}
    }
    hide(false);openPanel();refresh(true);if(msg)logStatus(msg,2500);
  }
  turn(){
    this.flip=!this.flip;this.layout();
    this.wire?.send({k:'flip',state:this.flip});
  }
  layout(){
    this.right=this.secondary!==this.flip;
    const side=this.right?'右屏':'左屏';
    document.documentElement.dataset.pane=this.right?'right':'left';
    update('seatLabel',side);
    update('linkInfo','本机为'+side+(this.secondary?'，声音由另一屏播放。':'，负责行程和声音。'));
    panorama.update();painter.resize();
    this.measure();
  }
  measure(){
    const own=painter.ar,other=this.remoteRatio||own;
    this.width=own/(own+other);
    this.shift=this.right?1-this.width:this.width-1;
    if(asking==='framing')framing.display();
  }
  aspect(local){return this.linked?local+(this.remoteRatio||local):local;}
  globalX(x){return this.linked?.5*(1+this.shift)+(x-.5)*this.width:x;}
  metrics(force=false){
    if(!this.linked)return;
    this.measure();
    const a=painter.ar;
    const level=this.secondary&&painter.limited&&painter.quality==='auto'?
      meshKeys.indexOf(painter.autoQuality):Math.max(...meshKeys.map((name,i)=>painter.pool.has(name)?i:0));
    const snapshot=[a,level,canvas.height].join('/');
    if(!force&&this.lastMetrics===snapshot)return;
    this.lastMetrics=snapshot;
    this.wire.send({k:'screen',a,level,height:canvas.height,framing:1});
  }
  read(m){
    if(!this.linked)return;
    const now=performance.now();
    if(m.k==='screen'&&Number.isFinite(m.a)&&m.a>.24&&m.a<8&&[0,1,2].includes(m.level)){
      this.noFrame=m.framing!==1;
      this.remoteRatio=m.a;this.remoteDetail=m.level;this.measure();
      framing.display();
      if(Number.isFinite(m.height))this.peerHeight=clamp(m.height,120,10000);
      return;
    }
    if(m.k==='echo'&&this.secondary&&Number.isFinite(m.at)&&Number.isFinite(m.there)){
      const rtt=now-m.at;if(rtt<0||rtt>1500)return;
      if(rtt<this.rtt+.35){
        const estimate=m.there+rtt*.5-now;
        this.clock=this.clock===null||Math.abs(estimate-this.clock)>10?estimate:mix(this.clock,estimate,.2);
        this.rtt=rtt;
      }
      return;
    }
    if(this.secondary){
      if(m.k==='flip'&&typeof m.state==='boolean'){this.flip=m.state;this.layout();return;}
      if(m.k!=='picture'||!Number.isFinite(m.stamp)||m.stamp<=this.lastRemote)return;
      const v=m.v;
      if(!Array.isArray(v)||v.length!==28||!v.every(Number.isFinite)||
        !rates.includes(v[2])||!Number.isInteger(v[16])||v[16]<0||v[16]>3||
        !Number.isInteger(v[20])||v[20]<-1||v[20]>22||v[8]<.4||v[8]>15||
        ![0,1,2].includes(v[25])||![0,1,2].includes(v[26])||!Number.isInteger(v[17])||v[17]<-1||v[17]>3||
        v.slice(12,16).some(a=>a<0||a>1)||!Number.isInteger(v[18])||v[18]<-1||v[18]>=views.length||
        Math.abs(v[1])>1e10||Math.abs(v[0])>1e9||Math.abs(v[6])>1000||Math.abs(v[7])>PI||
        Math.hypot(...v.slice(9,12))>150||Math.hypot(...v.slice(21,24))>150)return;
      if(!this.noFrame&&(![m.dx,m.dy].every(Number.isFinite)||Math.abs(m.dx)>.5||Math.abs(m.dy)>.161)){
        if(m.dx!==undefined||m.dy!==undefined)return;
      }
      if(!this.noFrame)framing.echo(m);
      this.lastRemote=m.stamp;
      if(this.clock===null)this.clock=m.stamp-now;
      this.record(m);
      if(!!v[24]!==hud.inert)hide(!!v[24]);
      if(!painter.limited||painter.quality!=='auto'||v[26]<=meshKeys.indexOf(painter.autoQuality))this.prepare(v[26]);
      if(!painter.pool.has(meshKeys[v[25]]))this.prepare(v[25]);
      return;
    }
    if(m.k==='place'){framing.receive(m);return;}
    if(m.k==='turn'){this.turn();return;}
    if(m.k!=='control'||!Array.isArray(m.args)||m.args.length>4||!m.args.every(Number.isFinite))return;
    const [x,y,z,bone]=m.args;
    if(m.name==='orbit'&&x!=null&&y!=null)cam.orbit(clamp(x,-PI,PI),clamp(y,-PI,PI));
    else if(m.name==='zoom'&&x>0)cam.magnify(clamp(x,.2,5));
    else if(m.name==='home')view(0);
    else if(m.name==='show')hide(false);
    else if(m.name==='toggle')hide();
    else if(m.name==='focus'&&Number.isInteger(bone)&&bone>=0&&bone<=22&&Math.hypot(x,y,z)<85){
      cam.lookAt({point:[x,y,z],bone},this.picture.motion);
    }
    refresh(true);
  }
  control(name,...args){
    if(!this.secondary)return false;
    this.wire?.send({k:'control',name,args});return true;
  }
  prepare(key){
    const name=meshKeys[key],now=performance.now();
    if(!name||painter.pool.has(name)||painter.pending.has(name)||painter.soft||painter.warming||
       painter.switching||now<this.triedAt)return;
    painter.geometry(name).then(()=>this.metrics(true)).catch(()=>{this.triedAt=performance.now()+8000;});
  }
  record(packet){
    this.frames.push(packet);
    if(this.frames.length>14)this.frames.shift();
  }
  capture(ts){
    const s=sim,c=cam,w=weather,requested=meshKeys.indexOf(painter.mesh.detail);
    const common=Math.min(requested,this.remoteDetail);
    if(this.lastMetrics&&this.peerHeight&&!painter.pool.has(meshKeys[common]))this.prepare(common);
    // i0–5 time and path, 6–11 optical pose, 12–17 four season weights
    // and destination, 18–23 orbit, 24–27 HUD, geometry and mapping.
    const v=[s.time,s.distance,s.rate,s.rounds,+s.playing,+(s.aimAt!==null),
      c.yaw,c.pitch,c.zoom,...c.pivot,...w.current,w.target,w.mode,c.view,+c.spin,c.part,...c.target,
      +hud.inert,common,requested,+s.draggingMap];
    const packet={k:'picture',stamp:ts,v,...framing.packet(c)};
    // Sample the exact same packet stream in both windows. A two-frame
    // interpolation delay absorbs normal packet jitter and independent rAF.
    if(ts-this.lastSent>=12.5){
      this.record(packet);this.wire.send(packet);this.lastSent=ts;
    }
  }
  sample(t,scene){
    const frames=this.frames;
    if(!frames.length)return false;
    let i=0;while(i+1<frames.length&&frames[i+1].stamp<t)i++;
    const a=frames[i],b=frames[Math.min(i+1,frames.length-1)];
    const u=a===b?0:clamp((t-a.stamp)/(b.stamp-a.stamp)),v=u<.5?a.v:b.v;
    const get=k=>mix(a.v[k],b.v[k],u);
    const c=scene.camera,w=scene.weather;
    scene.time=get(0);scene.distance=get(1);scene.rate=v[2];scene.rounds=v[3];scene.playing=!!v[4];
    scene.aimAt=v[5]?scene.distance:null;scene.draggingMap=!!v[27];
    c.heading=c.yaw=mix(a.v[6],wrappedAngle(a.v[6],b.v[6]),u);
    c.dx=this.noFrame?0:mix(a.dx||0,b.dx||0,u);c.dy=this.noFrame?0:mix(a.dy||0,b.dy||0,u);
    c.alt=c.pitch=get(7);c.goal=c.zoom=get(8);c.pivot=[get(9),get(10),get(11)];
    for(let j=0;j<4;j++)w.current[j]=get(12+j);
    w.target=v[16];w.mode=v[17];c.view=v[18];c.spin=!!v[19];c.part=v[20];
    c.target=v.slice(21,24);c.locked=true;c.focusAge=1;
    scene.motion.evaluate(scene.meter,scene.time);c.compose(this.aspect(painter.ar));
    this.level=meshKeys[v[25]];
    return true;
  }
  frame(ts,dt){
    this.metrics();
    if(!this.secondary){
      sim.travel(dt,this.aspect(painter.ar));
      this.capture(ts);
    }
    const t=ts+(this.secondary?(this.clock||0):0)-this.delay;
    if(!this.sample(t,this.picture)){
      sim.camera.compose(this.aspect(painter.ar));return sim;
    }
    return this.picture;
  }
  save(receive){
    const scene=this.picture||sim;
    if(!this.linked){
      this.draw(scene,true);canvas.toBlob(receive,'image/png');return;
    }
    // Export both frusta as one picture on the main WebGL context. Keep the
    // camera fixed and put the live half back before the next browser paint.
    const w=canvas.width,h=canvas.height,len=this.width,center=this.shift;
    const aspect=scene.camera.ar,limit=Math.min(painter.maxSize,6144);
    const rows=Math.max(1,Math.floor(Math.min(h,limit,limit/aspect,Math.sqrt(10616832/aspect))));
    try{
      this.width=this.shift=0;canvas.width=Math.round(rows*aspect);canvas.height=rows;
      this.draw(scene,true);canvas.toBlob(receive,'image/png');
    }finally{
      this.width=len;this.shift=center;canvas.width=w;canvas.height=h;
      this.draw(scene);
    }
  }
  pick(scene,x,y){
    const actual=painter.mesh;
    if(this.linked&&painter.pool.has(this.level))painter.mesh=painter.pool.get(this.level);
    try{return painter.pick(scene,x,y);}finally{painter.mesh=actual;}
  }
  draw(scene,final=false){
    const actual=painter.mesh;
    if(this.linked&&painter.pool.has(this.level))painter.mesh=painter.pool.get(this.level);
    try{painter.paint(scene,final);}finally{painter.mesh=actual;}
  }
}
// Coordinates of individual artwork cels in the original, unmodified paintings.
// Numbering is shared by all seasons so that a branch grows on the same tree.
const rectangles=new Float32Array([
  18,1,775,503, 903,1,1402,502, 68,504,715,1019, 752,517,1534,1008,
  14,3,751,534, 882,1,1416,530, 20,666,742,954, 756,536,1528,1014,
  52,15,695,501, 817,1,1477,488, 22,553,754,980, 870,505,1410,1017,
  12,1,750,540, 858,1,1395,532, 10,664,740,967, 741,536,1520,1013,
  6,4,738,498, 805,4,1490,506, 10,542,750,1005, 764,552,1526,1012,
  51,0,735,511, 807,0,1455,475, 59,521,711,1023, 763,476,1527,1024
]);
const proportions=[1.508,.994,1.256,1.59,1.394,1.01,2.5,1.61,1.323,1.354,1.715,1.,0,0,0,0,0,0,0,0,0,1.481,1.365,1.599,1.656];
const flex=[.014,.021,.011,.018,0,0,0,0,.068,.06,.088,0,0,0,0,0,0,0,0,0,0,.069,.04,.102,.079];
proportions[30]=2.;proportions[31]=2.;proportions[32]=1.;proportions[33]=2.86;proportions[34]=2.43;
flex[30]=.036;flex[31]=.048;flex[32]=.052;flex[33]=.058;flex[34]=.043;
// Registration in the untrimmed paintings (from top left). A binary edge of
// the atlas is seldom the end of a stem: for example the oak leans to the
// right, and its foot is only 36% of the way across its rectangle.
const rootU=[.363,.530,.462,.494,.5,.507,.5,.5,.418,.405,.468];
const rootV=[.952,.974,.946,.861,.951,.952,.906,.933,.909,.856,.854];
for(const [id,x,y] of [[21,.431,.886],[22,.493,.909],[23,.478,.87],[24,.45,.872],
    [30,.5,.931],[31,.5,.927],[32,.299,.988],[33,.5,.864],[34,.5,.895]]){
  rootU[id]=x;rootV[id]=y;
}
// 3 vec4 for screen-space particles or art attributes, 3 for a registration
// point on the sheet and its two metric image axes. Nothing here is a mesh.
const CEL_SIZE=24;
const ROLL=36, BINS=6*ROLL, STRIP=LENGTH/BINS;
class Orchard{
  constructor(){
    this.bins=Array.from({length:BINS},()=>[]);
    this.cels=[];
    this.words=randomSeed(71401);
    this.samples=new Float32Array(6144*CEL_SIZE);
    this.settle();
    this.seeds();
    this.divideTrees();
    this.undergrowth();
    // Cache every anchor in one unchanging coordinate system. Each frame
    // needs one rotation for the whole stand, independent of the camera.
    for(const bin of this.bins)for(const a of bin){
      const theta=a.s/RADIUS,rad=RADIUS+a.x;
      a.east=rad*cos(theta);
      a.north=-rad*sin(theta);
    }
    const rnd=this.words;
    this.blown=Array.from({length:632},()=>[rnd(),rnd(),rnd(),rnd()*TAU,rnd()]);
    this.stats={};this.landings=[];this.lastStep=[];
    this.tiles=new Map();this.cacheKey='';this.close=[];
  }
  plant(id,s,x,h,value=1,flip=0){
    const r=this.words;
    const sig=flip||((id<4||id===7||id===8||id===9||id===10||id>20)&&r()<.42?-1:1);
    const a={id,s:mod(s,LENGTH),x,h,phase:r()*37.16,flip:sig,tint:value*(.946+r()*.098)};
    this.bins[Math.floor(a.s/STRIP)%BINS].push(a);
    return a;
  }
  divideTrees(){
    // The fir and poplar watercolours each show three trees. Plant the
    // individual trunks, so looking back reverses their order in depth.
    // Transform the two companions from local tangent coordinates once.
    const scatter=(tree,along,across,height,phase)=>{
      const r=RADIUS+tree.x+across,theta=Math.atan2(along,r);
      const a={...tree,s:mod(tree.s+RADIUS*theta,LENGTH),x:Math.hypot(r,along)-RADIUS,
        h:tree.h*height,main:tree.phase,phase:tree.phase+phase,flip:phase>0?-tree.flip:tree.flip,
        tint:tree.tint*(phase>0?.972:1.014)};
      this.bins[Math.floor(a.s/STRIP)%BINS].push(a);
    };
    // Tall woods live beyond the widest camera orbit. No branch of their
    // visibility function is allowed to follow the camera's angle. Preserve
    // the little roadside saplings between this belt and the road.
    for(const t of this.bins.flat()){
      t.turn=t.turn??t.phase;
      if(t.id<=2&&t.phase<=20.13){
        const x=t.x,side=Math.sign(x);
        if(Math.abs(x)<53.&&(t.id!==0||t.phase>7.)){
          const sap={...t,id:t.id===0?3:t.id,phase:t.phase+2.71,main:t.phase,x,low:true,
            h:t.id===0?2.4:3.1+2.23*(.5+.5*sin(t.phase*29.3)),s:mod(t.s+2.6*cos(t.phase*2),LENGTH)};
          this.bins[Math.floor(sap.s/STRIP)%BINS].push(sap);
        }
        if(!t.oak){
          const wood=sin(t.s*.04+x*.067);
          t.x=side*(145.+.347*Math.abs(x)+11.*sin(t.phase*.851)+9.*wood);
          t.h*=1.+.0037*(Math.abs(t.x)-Math.abs(x))+(Math.abs(x)<53.?.14:0.);
          if(Math.abs(short(t.s,LENGTH))<155.)t.h*=.76;
        }
      }
      if((t.id!==1&&t.id!==2)||t.phase>20.13)continue;
      const a=.674*sin(t.phase),d=t.h*(t.id===1?.284:.36);
      scatter(t,cos(a)*d,sin(a)*d,t.id===1?.727:.604,8.24);
      scatter(t,-cos(a)*d,-sin(a)*d+.13*t.h,t.id===1?.553:.751,-6.27);
    }
  }
  settle(){
    const r=this.words;
    const between=(lo,hi)=>lo+r()*(hi-lo);
    // This field is periodic in arc length. No background is torn down at a border.
    for(let j=0;j<BINS;j++){
      const s=j*STRIP,leg=Math.round(s/SPAN)%6,quiet=Math.abs(short(s,LENGTH))<78;
      const meadow=leg===0||leg===3,forest=leg===5;
      for(const side of [-1,1]){
        for(let t=0;t<3;t++){
          if(quiet)continue;
          let x=side*(between(0,29)+[35,72,110][t]);
          const count=[.17,.76,.44,.58,.41,1.65][leg]*(t===0?.49:1);
          const p=s+between(-8,8);
          for(let q=r();q<count;q++){
            const n=p+between(-7,7);
            let id=forest||leg===1&&r()<.74||leg===2&&r()<.72?2:r()<.42?1:0;
            if(t===0&&id===0&&r()<.4)id=3;
            this.plant(id,n,x,id===3?between(2.4,5):between(7,18.4)*(forest?1.28:1));
            if(id===0||r()<.28)this.plant(3,n-6,x+side*2,between(2.,4.25));
          }
        }
        // Tufts along both verges, then groups across the near hillside.
        for(let m=0;m<8;m++){
          const sx=s+between(0,STRIP),x=side*(10.15+between(0,6.9));
          this.plant(r()<.29?(r()<.68?9:8):10,sx,x,between(.33,1.14));
        }
        for(let m=0;m<13;m++){
          const sx=s+between(0,STRIP),route=between(16.8,67);
          const id=r()<(meadow?.39:.19)?(r()<.45?8:9):10;
          const z=between(.5,1.81)*(meadow?1.22:1);
          this.plant(id,sx,route*side,z);
        }
        if(!quiet&&r()<.36)this.plant(3,s+between(-4,7),side*between(15,39),between(1.46,3.94));
      }
    }
    const camp=(s,x,size=1)=>{
      this.plant(4,s,x,8.9*size);
      this.plant(1,s+10,x+Math.sign(x)*7,16*size);
      this.plant(3,s-7.4*size,x+1.7,3.5*size);
    };
    const fence=(s,x,n)=>{
      for(let k=0;k<n;k++)this.plant(6,s+k*5.22,x+sin(k*.33)*.64,2.18,1,1);
    };
    const mill=(s,x,h)=>{
      this.plant(5,s,x,h);
      this.plant(1,s-13,x*1.09,h*.71);
      this.plant(3,s+7,x*1.018,3.8);
    };
    // The starting meadow opens towards the road ahead.
    this.plant(0,7.7,-144,27.9).oak=true;
    this.plant(3,43,-28,3.4);
    this.plant(1,-76,-41,16.6);
    this.plant(32,40.35,60.5,4.08,1,1);
    this.plant(3,-31,-36,3.2);
    this.plant(30,34,56,3.62,1.,-1).turn=1.15;
    this.plant(9,32,41,3.44);
    this.plant(10,38,38,2.73);
    this.plant(31,16,70,7.5,1.,1).turn=.804;
    this.plant(31,39,54,5.82,1.,1).turn=1.06;
    this.plant(31,26,61,6.73,1.,1).turn=1.284;
    for(const side of [-1,1]){
      for(let i=0;i<30;i++){
        this.plant(i%3===0?8:9,between(-231,226),side*between(23,56),between(1.3,3.92));
      }
    }
    // The same objects remain in place while the camera turns or the weather changes.
    const B=SPAN;
    camp(B-159,-45,.86);camp(B-38,43,1.24);camp(B+37,-28,1.2);
    camp(B+133,36,.92);camp(B+180,-65,1.12);
    this.plant(7,B+8,-123,17);
    fence(B-145,-23,12);fence(B-39,-28,11);fence(B+50,-26,9);fence(B-180,29,17);
    fence(B+73,21,13);fence(B+139,-23,8);
    this.plant(2,2*B+53,-24,16);
    this.plant(2,2*B-62,-53,15.8);
    this.plant(0,2*B-79,25,17.1);
    camp(B*2+137,-62,1.21);fence(2*B+150,-35,13);
    fence(2*B-175,19,8);
    for(const [s,x,h] of [[-183,39,19],[-144,-70,24],[-56,36,19],[24,-48,21],[75,-121,18],[158,64,22],[187,-45,19]]){
      mill(3*B+s,x,h);
    }
    camp(3*B-20,-82);fence(3*B+38,-30,12);
    for(let i=0;i<5;i++){
      const p=4*B-199+83*i;
      this.plant(7,p,-between(65,114),between(18,29));
      this.plant(7,p+44,between(69,110),between(17,28));
      camp(p+17,-between(26,47),between(.85,1.25));
      camp(p-14,between(24,49),between(.8,1.18));
      fence(p+16,25,6);
    }
    this.plant(7,B*4+24,-72,22);
    camp(5*B-117,-46);camp(5*B+107,47);
    for(let j=-175;j<=174;j+=14){
      const side=r()>.5?1:-1;
      this.plant(2,5*B+j,side*between(17,44),between(12,23));
      this.plant(3,5*B+j+4,side*between(15,32),between(2.1,4.3));
    }
  }
  seeds(){
    // Tussocks come in families. A scatter of poppies at a bend, a field
    // of sunflowers near the mills, almost nothing in the deep spruce wood.
    const r=randomSeed(4901);
    const pat=(id,s,x,h,n)=>{
      for(let j=0;j<n;j++){
        let a=(r()-.5)*h*5,b=(r()-.5)*h*2.61;
        this.plant(id,s+a,x+b,h*(.39+.773*r()));
        if(j%2===0)this.plant(10,s+a-.22,x+b+.53,h*.81);
      }
    };
    for(let i=0;i<BINS;i++){
      const s=i*STRIP,leg=Math.round(s/SPAN)%6;
      for(const side of [-1,1]){
        const active=leg===3||leg===0;
        const p=r();
        if(p<(active?.92:.73)){
          const id=leg===3&&p>.47?22:leg===1||leg===2&&p>.26?21:leg===5?23:p<.33?24:23;
          const shift=s+STRIP*r();
          pat(id,shift,side*(18.+r()*20.),.88+r()*(active?1.89:1.36),2+Math.floor(r()*5));
          if(leg===3&&id===22)pat(22,shift-6,side*(24+r()*6),2.2,7);
        }
        if(leg!==5&&r()<.82)pat(r()<.3?23:r()<.54?9:21,s+4.*r(),side*(45.+16.*r()),2.06+r()*2.1,3);
      }
    }
    pat(24,19,39,2.65,2);
    pat(21,1,44,2.52,3);
    pat(23,35,44,2.5,3);
    pat(23,-6,38,2.2,4);
    pat(8,67,-28,1.9,5);
    // A few long, irregular strokes of near meadow cross the bottom of
    // the frame. Each has its own position, bearing and wind phase.
    for(let j=0;j<BINS;j++){
      const s=j*STRIP,leg=Math.round(s/SPAN)%6;
      for(const side of [-1,1]){
        if(side===1&&Math.abs(short(s-27,LENGTH))<24)continue;
        this.plant(31,s+5.*r(),side*(48+27*r()),3.21+r()*4.1,.973,1);
        this.plant(31,s+6.*r(),side*(26+15*r()),1.14+r()*2.12,.96,1);
        if(leg===0||(leg===1||leg===3||leg===4)&&r()<.36){
          if(r()<.55)this.plant(r()<.5?30:32,s+r()*11.,side*(41+r()*37.),1.43+r()*3.63,1.,r()<.3?-1:1);
        }
      }
    }
    for(let j=1;j<22;j++){
      const side=r()<.5?1:-1;
      const s=(j+.4)*LENGTH/22;
      this.plant(0,s,side*(39+r()*9),11+r()*6);
    }
  }
  undergrowth(){
    // Close views of the field are clusters of short painted seed heads.
    // All clumps have immutable bearings and root positions. A jittered
    // distribution avoids rows when seen at eye level or along a fence.
    const r=randomSeed(976505);
    for(let j=0;j<BINS;j++){
      for(const side of [-1,1]){
        const section=Math.round(j/ROLL)%6,reed=section===1||section===5;
        for(let k=0;k<78;k++){
          const x=10.9+(k+r())*1.08,s=STRIP*(j+r());
          const patch=.42*sin(x*.42+s*.21)+.32*sin(.47*s-.13*x)+.16*sin(.81*x+.43*s);
          const h=(1.37+2.311*r()+.733*patch)*(.414+.586*ramp(11.,32.,x));
          const v=reed?.884+.139*r():.947+.109*r();
          const flowers=patch>.12&&k%3===1&&!reed;
          const a=this.plant(flowers?34:33,s,x*side,h,v,r()<.23?-1:1);
          a.turn=(r()-.5)*PI;
        }
      }
    }
    // On a wide shot the camera travels farther out than the main field.
    // Continue the meadow on the same sheet to either side of that orbit.
    for(let j=0;j<BINS;j++)for(const side of [-1,1]){
      const leg=Math.round(j/ROLL)%6,reed=leg===1||leg===5;
      for(let k=0;k<38;k++){
        const x=94.43+(k+r())*1.54,s=STRIP*(j+r());
        const h=(1.31+1.51*r())*(1.-.285*ramp(95.,114.,x));
        const a=this.plant(!reed&&r()<.156?34:33,s,side*x,h,reed?.914:.982,r()<.19?-1:1);
        a.turn=(r()-.5)*PI;
      }
    }
  }
  nearby(eye,mc,ms){
    // Only a few square metres can fill the lower edge of a very low lens.
    // Page small sections of dense, painted grass in that area. Each patch
    // is addressed by an absolute map square, including across the loop.
    if(eye[2]>10.6)return [];
    const edge=9,reach=21;
    const east=mc*(RADIUS+eye[0])+ms*eye[1],north=mc*eye[1]-ms*(RADIUS+eye[0]);
    const i0=Math.floor((east-reach)/edge),i1=Math.floor((east+reach)/edge);
    const j0=Math.floor((north-reach)/edge),j1=Math.floor((north+reach)/edge);
    const key=[i0,j0,i1,j1].join('/');
    if(key===this.cacheKey)return this.close;
    const keep=new Map();this.close=[];
    for(let i=i0;i<=i1;i++)for(let j=j0;j<=j1;j++){
      const at=(i+126)*512+(j+126);
      let tile=this.tiles.get(at);
      if(!tile){
        tile=[];
        const r=randomSeed(Math.imul(i,751021)^Math.imul(j,13911173)^214039);
        for(let t=0;t<64;t++){
          const E=edge*(i+((t%8)+r())/8),N=edge*(j+((t>>3)+r())/8);
          const x=Math.hypot(E,N)-RADIUS;
          if(Math.abs(x)<10.1||Math.abs(x)>159.)continue;
          const s=mod(-Math.atan2(N,E)*RADIUS,LENGTH);
          const leg=Math.round(s/SPAN)%6,shade=leg===1||leg===5;
          const id=!shade&&r()<.108?34:33;
          const h=(.917+r()*.837)*(.479+.521*ramp(10.,14.,Math.abs(x)));
          tile.push({east:E,north:N,x,s,h,id,near:true,phase:r()*33.4,turn:PI*r(),
            flip:r()<.191?-1:1,tint:(shade?.871:.947)+.135*r()});
        }
      }
      keep.set(at,tile);
      this.close.push(...tile);
    }
    this.tiles=keep;this.cacheKey=key;
    return this.close;
  }
  append(x,y,w,h,angle,kind,phase,alpha,mist,lum,depth){
    if(alpha<=.003||this.ptr>=this.samples.length)return;
    const t=this.samples,j=this.ptr;this.ptr+=CEL_SIZE;
    t[j]=x;t[j+1]=y;t[j+2]=w;t[j+3]=h;t[j+4]=cos(angle);t[j+5]=sin(angle);
    t[j+6]=kind;t[j+7]=phase;t[j+8]=alpha;t[j+9]=mist;t[j+10]=lum;t[j+11]=depth;
    t.fill(0,j+12,j+CEL_SIZE);
  }
  rooted(k,a,fog,light,phase,wind,x,y,z,ux,uy,uz,rx,vx,vy,vz,ry){
    if(a<=.003||this.ptr>=this.samples.length)return -1;
    const t=this.samples,j=this.ptr;this.ptr+=CEL_SIZE;
    t[j]=t[j+1]=t[j+2]=t[j+3]=t[j+4]=t[j+5]=0;
    t[j+6]=k;t[j+7]=phase;t[j+8]=a;t[j+9]=fog;t[j+10]=light;t[j+11]=wind;
    t[j+12]=x;t[j+13]=y;t[j+14]=z;t[j+15]=1;
    t[j+16]=ux;t[j+17]=uy;t[j+18]=uz;t[j+19]=rx;
    t[j+20]=vx;t[j+21]=vy;t[j+22]=vz;t[j+23]=ry;
    return j;
  }
  sprigs(sim){
    const cam=sim.camera,t=sim.time,m=sim.meter;
    const back=this.cels;back.length=0;
    const eye=cam.eye,right=cam.right,look=cam.look,up=cam.up;
    const h=eye[2],fadeBelow=ramp(.754,1.925,h);
    if(fadeBelow<.001)return;
    // Choose bins from the two tangents to the circle of visibility, not
    // from a symmetric guess at the traveller. This also covers the inner
    // verge when the camera is behind the machine at its widest setting.
    const j=Math.floor(m/STRIP),mCos=cos(m/RADIUS),mSin=sin(m/RADIUS);
    const strength=.8+.22*sin(t*1.47)+.21*sin(.647*t);
    const season=sim.weather.current,snow=season[3];
    // The far wash must take over *after* the furthest tree has faded.
    const reach=310.;
    let count=0;
    // All measurements below (including shadow widths) are in metres.
    // Screen coordinates are used only for culling and protecting the subject.
    const rangeBins=Math.ceil(RADIUS*Math.asin(reach/RADIUS)/STRIP)+1;
    const last=j+rangeBins;
    for(let z=j-rangeBins;z<=last+1;z++){
      const list=z>last?(snow>.9999?[]:this.nearby(eye,mCos,mSin)):this.bins[mod(z,BINS)];
      for(const a of list){
        const id=a.id,small=id>=8,tree=id<3,high=tree||id===4||id===5;
        if(id>=33&&snow>.9999)continue;
        if(id===7)continue;
        if(id<4&&(a.main??a.phase)>20.13)continue;
        if(id===4&&a.phase>18.02)continue;
        if(id===5&&a.phase>25.4)continue;
        if(small&&id<30&&a.phase>(id===23?1.63:id===22?13.9:id===8?2.21:id===10?6.75:5.18))continue;
        // Inverse of meadow() in country.glsl. No heading, camera pan or
        // elapsed time enters the placement of a plant on this circular strip.
        const X=mCos*a.east-mSin*a.north-RADIUS,Y=mSin*a.east+mCos*a.north;
        const rr=X*X+Y*Y;
        if(rr>=reach*reach)continue;
        const x=X-eye[0],y=Y-eye[1],depth=x*look[0]+y*look[1]-h*look[2];
        if(depth<(a.near?2.6:4.6))continue;
        if(id>=33&&x*x+y*y>(a.near?441:129*129))continue;
        const range=Math.hypot(x,y),p=cam.focal/depth;
        const w=proportions[id]*a.h, width=p*w, height=a.h*p;
        const base=.5+cam.dy+p*(x*up[0]+y*up[1]-h*up[2]);
        const u=.5+cam.dx+p*(x*right[0]+y*right[1])/cam.ar;
        const f=width*(id===1?.22:id===2?.322:.72);
        if(base>1.09+f||base+height*1.36+f<-.04||Math.abs(u-.5)>.592+f*1.38/cam.ar)continue;
        if(id>=33&&(base>1.09+f||base+height*.827+f*.25<-.048||Math.abs(u-.5)>.531+1.383*f/cam.ar))continue;
        const elevation=Math.atan2(h,Math.max(.001,range));
        const bird=ramp(.623,1.19,elevation);
        const fromRoad=Math.sqrt(rr);
        let alpha=fadeBelow*(1.-(small?ramp(96,139,range):ramp(216,reach,fromRoad)));
        const inFront=1-ramp(-1.,5.,depth-cam.distance);
        if(id>=33){
          if(a.near){
            alpha*=ramp(2.6,4.7,depth)*(1.-ramp(10.4,21.,range))*(1.-ramp(5.5,10.6,h));
          }else alpha*=ramp(4.6,9.5,depth)*(1.-ramp(84.,129.,range));
          alpha*=(1.-ramp(.358,.923,elevation))*(1.-ramp(.52,1.09,height));
        }else if(tree){
          if(a.low)alpha*=ramp(5.7,12.,depth)*(1.-ramp(.492,1.,height));
        }else if(high){
          const edge=Math.abs(u-.5-cam.dx)-.35*f/cam.ar;
          const room=1.-inFront*(1.-ramp(.181,.249,edge));
          alpha*=mix(ramp(11.,17.,depth)*room,1.,bird);
          if(id===5)alpha*=1.-ramp(.69,1.39,elevation);
          alpha*=1.-ramp(1.5,1.96,height);
        }else if(!small){
          alpha*=ramp(7.,19.,depth)*(1.-inFront*.92*(1.-ramp(.22,.416,Math.abs(u-.5-cam.dx)))*ramp(.178,.372,height));
        }else{
          alpha*=ramp(5.8,14.,depth)*(1.-ramp(.421,.799,height));
          if(id>=30){
            // Let a bloom cross the lower frame intact. Thin the very
            // nearest stems only when the lens is down within the grass.
            alpha*=1.-ramp(.53,1.14,elevation);
            alpha*=1.-ramp(.127,.382,base-cam.dy);
            alpha*=1.-ramp(.205,.47,height)*(1.-ramp(1.95,4.69,h));
          }
          alpha*=1.-ramp(.728,1.292,elevation);
        }
        if(alpha<.006)continue;
        const fog=tree?.315*ramp(113,313,fromRoad)+.139*ramp(82,285,range):
          id===3?.296*ramp(47,216,range):.527*ramp(66,233,range);
        // The only movable part of an upright cel is the painted foliage.
        // Bend is measured in UV units and attenuates to exactly zero at a root.
        const gust=(id<4||small)?flex[id]/proportions[id]*strength*a.flip*
          (sin(t*1.94+a.phase)+.334*sin(3.17*t+a.s*.123)+.361*sin(.976*t+.091*a.s)):0;
        const q=short(a.s-m,LENGTH)/RADIUS;
        let ux=right[0],uy=right[1],widthM=w;
        if(tree){
          // Cylindrical silhouette of a tree. The bearing to its own
          // registered trunk is independent of the other trees in the shot.
          ux=y/Math.max(.001,range);uy=-x/Math.max(.001,range);
        }else if(id===6){
          ux=-sin(q);uy=-cos(q);widthM*=1.086*(RADIUS+a.x)/RADIUS;
        }else if(small&&id!==32){
          // A strip of painted grass has many feet. Rotate its base with
          // the terrain, even when it becomes edge-on to a revolving view.
          ux=cos(a.turn-q);uy=sin(a.turn-q);
          const facing=Math.abs(ux*y-uy*x)/Math.max(range,.001);
          alpha*=id>=31?ramp(.08,.418,facing):ramp(.255,.649,facing);
        }
        if(alpha<.006)continue;
        const c={x:X,y:Y,d:depth,id,phase:a.phase,alpha,fog,lum:a.tint,gust,root:a,
          ux:ux*widthM*a.flip,uy:uy*widthM*a.flip,vz:a.h};
        if(bird>0.&&id<=4){
          // A plan view is pinned to the very same point on the ground.
          // Camera heading is already in the projection matrix.
          const topID=id===4?28:id===2?27:26;
          const size=w*(id===1?.362:id===2?.473:id===3?.99:id===4?1.03:.872);
          const turn=(id===4?-Math.sign(a.x)*PI/2:a.phase)-q;
          const ax=cos(turn)*size,ay=sin(turn)*size;
          back.push({...c,d:depth-.04,id:topID,alpha:alpha*bird,
            ux:ax,uy:ay,vz:0,vx:-ay*.79,vy:ax*.79,gust:0});
          c.alpha=alpha*(1.-ramp(.162,.963,bird));
        }
        if(c.alpha>.006)back.push(c);
        // Contact and directional washes are decals in the ground plane.
        // Their centres and axes share the same projection as each trunk.
        const footprint=widthM*(id===1?.315:id===2?.438:id===32?.28:id===0?.401:.841);
        const blooms=id===22?season[1]+season[2]:(id===21||id===24)?season[0]+season[1]:1.;
        const damp=!small?1.-snow*.235:(id===32||id===30||id===34)?season[0]+season[1]+.037*season[2]:
                   id>=31?1.-snow:blooms*(1.-ramp(.2,.92,snow));
        if(!small||height>.012){
          const length=footprint*(id===6?.118:tree?.566:small?.239:.427);
          const tx=(small&&id!==32)||id===6?ux:cos(a.turn-q);
          const ty=(small&&id!==32)||id===6?uy:sin(a.turn-q);
          this.rooted(13,alpha*damp*(tree?.635:id>=33?.087:small?.293:.459),0,1,0,0,X,Y,0,
             tx*footprint,ty*footprint,0,.5,-ty*length,tx*length,0,.5);
          if(high||id===3){
            const across=(id===0?w*.94:footprint*1.19);
            const along=across*.82+a.h*.71;
            this.rooted(13,alpha*damp*.37,0,1,0,0,X,Y,0,
              .969*across,.253*across,0,.5,-.253*along,.969*along,0,.254);
          }
        }
        count++;
      }
    }
    back.sort((a,b)=>b.d-a.d);
    for(const a of back){
      const k=a.id,plan=k>=26&&k<=29;
      a.slot=this.rooted(k,a.alpha,a.fog,a.lum,a.phase,a.gust,a.x,a.y,0,
        a.ux,a.uy,0,plan?.5:rootU[k],a.vx||0,a.vy||0,a.vz,plan?.5:1.-rootV[k]);
      if(k===5){
        // The axle is a fixed point in the upright mill painting.
        const w=a.vz*.982,theta=-t*.608+a.phase,b=cos(theta)*w,e=sin(theta)*w;
        this.rooted(11,a.alpha,a.fog,a.lum,a.phase,0,a.x,a.y,.58*a.vz,
          right[0]*b,right[1]*b,e,.505,-right[0]*e,-right[1]*e,b,.513);
      }
    }
    this.stats.foliage=count;
  }
  dust(sim){
    const t=sim.time,cam=sim.camera;
    const level=ramp(.754,1.925,cam.eye[2]);
    if(!level)return;
    for(let foot=0;foot<4;foot++){
      const p=12*foot,phase=model.imprints[p+2];
      const step=Math.floor(sim.distance/STEP+phase);
      if(this.lastStep[foot]===step-1&&sim.aimAt===null){
        const a=(step-phase)*STEP;
        const birth=t-(sim.distance-a)/(sim.rate*PACE);
        this.landings.push({foot,a,birth});
      }
      this.lastStep[foot]=step;
    }
    this.landings=this.landings.filter(e=>t-e.birth<.846&&Math.abs(e.a-sim.distance)<53.);
    for(let item of this.landings){
      const age=t-item.birth,f=age/.846;
      if(f<0)continue;
      const a=ramp(0.,.09,f)*(1-ramp(.06,1.,f));
      for(let j=0;j<3;j++){
        const k=item.foot*12+j*4,phase=k*34.99+item.a;
        const x=model.imprints[k],s=item.a+model.imprints[k+1]-sim.distance;
        const land=(RADIUS+x),ray=s/RADIUS;
        const pos=[land*cos(ray)-RADIUS+age*.526*sin(phase),
          -land*sin(ray)+age*.374*cos(phase),.063+f*(.48+.367*sin(phase))];
        const [u,v,d,p]=cam.project(pos,true);
        if(d<=.4||u+cam.dx<-.25||u+cam.dx>1.25||v+cam.dy<-.25||v+cam.dy>1.25)continue;
        const span=p*(1.063+2.475*f);
        this.append(u,v,span,span*(.49+.37*f),sin(phase)*f*.643,25,phase,
          level*a*(.476+sim.weather.current[3]*.317),0,1,d-.28);
      }
    }
  }
  chimney(sim){
    const c=sim.camera,t=sim.time,pose=sim.motion;
    for(let i=0;i<2;i++){
      const step=.193,n=i?18:27,s=i*3;
      for(let j=n-1;j>=0;j--){
        const f=t/step+i*.37,life=j+mod(f,1),age=life*step;
        const q=(Math.floor(f)-j)*2.39+i*5.456,progress=life/n;
        const pos=[pose.tips[s]+age*.304+sin(q)*age*.257+.52*sin(2*age)*age*.25,
          pose.tips[s+1]+age*(3.433+.34*sin(q))+.326*sin(2.488*age),
          pose.tips[s+2]+.24+age*(2.645+.35*cos(q))+.648*sin(1.026*age)];
        const [x,y,z,p]=c.project(pos,true);
        const w=p*(2.791+age*(1.376+.13*cos(q)))*(i?.688:1.);
        if(z<1.||x+c.dx+w/c.ar<0||x+c.dx-w/c.ar>1||y+c.dy+w<0||y+c.dy-w>1)continue;
        const a=(.565+.061*cos(q))*(1.-ramp(.071,1.,progress))*ramp(0.,.94,life)*(i?.78:1.);
        this.append(x,y,w,w,q+.133*age,12,q,a,0,1,z);
      }
      const [x,y,z,p]=c.project([pose.tips[s],pose.tips[s+1],pose.tips[s+2]+.324],true);
      const w=p*(i?1.969:2.654)*(1.+.072*cos(t*3.6));
      this.append(x,y,w,w,sin(t),12,0,.61,0,1,z);
    }
  }
  weather(sim){
    const t=sim.time,c=sim.camera,s=sim.meter,season=sim.weather.current;
    // All seeds live on the same closed ribbon as the travelling machine.
    const mt=mod(s/LENGTH,1);
    const az=1.06465-c.yaw;
    for(let i=0;i<9;i++){
      const pan=az+TAU*(mt-.0513+t*.00441)+.0334*i-.008*sin(19.45*i);
      const p=short(pan,TAU/2.);
      if(Math.abs(p)>1.44)continue;
      let u=.5+Math.tan(p)*c.focal/c.ar;
      let y=.5+(.197+.011*(i<4?i:8-i)+.011*sin(i*5.+t*.442)+.024*sin(t*.27)+c.pitch)*c.focal;
      const w=(.009+.003*(i%3))*c.focal;
      this.append(u,y,w,w*.62,.043*sin(t+i),18,i*2.3574,.752*(1.-ramp(1.27,1.44,Math.abs(p))),0,1,206);
    }
    for(let i=0;i<this.blown.length;i++){
      const [sx,sy,z,q,r]=this.blown[i];
      const depth=14+z*126;
      const baseX=sx+1.16*(-4*c.yaw/TAU+mt*(2+Math.floor(28*(1-z))));
      let weight=1.-ramp(.79,1.,z);
      const idx=i%4;
      const kind=idx===0?15:idx===1?14:idx===2?16:17;
      const strength=season[[0,2,3,1][idx]];
      if(strength<.004)continue;
      const sp=kind===16?.047:kind===17?.012:.061;
      const x=mod(baseX+t*sp*(.47+r*.68)+.019*sin(1.72*t+q),1.16)-.08;
      let y=1.06-mod(sy+t*sp*(.83+r*.62)+.025*sin(t*1.52+q)-.28*c.pitch,1.12);
      if(kind===17)y=.072+.34*sy+.033*sin(t+q);
      const side=clamp(c.focal*.079/depth,.0014,.0097)*(kind===16?1.61:kind===17?1.31:1.95);
      const w=side*(kind<=15?.34+.89*Math.abs(sin(t*1.52+q)):1.);
      const alpha=strength*weight*(kind===17?.55:.887)*ramp(0,.20,Math.abs(x-.5-c.dx)+.39*Math.abs(y-.5-c.dy));
      this.append(x-c.dx,y-c.dy,w,side,2.1*t+q,kind,q,alpha,0,1,depth);
    }
  }
  fill(sim){
    this.ptr=0;
    this.sprigs(sim);
    this.weather(sim);
    this.dust(sim);
    this.chimney(sim);
    return this.ptr/CEL_SIZE;
  }
}
// A WebGL 2 renderer with a rigid articulated actor, a light map, and a
// single composited picture plane. Local and hosted builds share the same renderer.
const nextPaint=()=>new Promise(done=>requestAnimationFrame(done));
// Small offline RFC 1951 reader for car WebViews built before DecompressionStream.
// Limited to one of the game's known, size-bounded gzip members.
function n5UnpackScene(bytes){
  const fail=()=>{throw Error('场景压缩包损坏，请重新加载。');};
  if(bytes.byteLength<18||bytes[0]!==31||bytes[1]!==139||bytes[2]!==8||(bytes[3]&224))fail();
  let view=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength);
  let end=bytes.byteLength-8,n=view.getUint32(end+4,true),start=10;
  if(!n||n>96*1024*1024)fail();
  let flags=bytes[3];
  if(flags&4)start+=2+view.getUint16(start,true);
  for(let f of [8,16])if(flags&f){while(start<end&&bytes[start++]){}}
  if(flags&2)start+=2;
  if(start>=end)fail();
  let at=start*8,until=end*8;
  const out=new Uint8Array(n);let count=0;
  function look(width){
     let i=at>>>3;
     return ((bytes[i]|(bytes[i+1]<<8)|(bytes[i+2]<<16))>>>(at&7))&((1<<width)-1);
  }
  function take(width){const q=look(width);at+=width;if(at>until)fail();return q;}
  function tree(lengths){
    let hist=new Uint16Array(16),next=new Uint16Array(16),width=0;
    for(const v of lengths)if(v){if(v>15)fail();hist[v]++;width=Math.max(width,v);}
    const table=new Uint32Array(1<<width);
    let control=0;
    for(let i=1;i<=width;i++){
       control=(control+hist[i-1])<<1;
       if(control+hist[i]>1<<i)fail();
       next[i]=control;
    }
    for(let i=0;i<lengths.length;i++){
       const l=lengths[i];if(!l)continue;
       let code=next[l]++,index=0;
       for(let bit=0;bit<l;bit++){index=index*2+(code&1);code>>>=1;}
       for(let j=index;j<table.length;j+=1<<l)table[j]=l<<16|i;
    }
    return {table,width};
  }
  function symbol(t){
     const v=t.table[look(t.width)];
     if(!v)fail();
     at+=v>>>16;
     if(at>until)fail();
     return v&65535;
  }
  const runs=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
  const lengths=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
  let final=0,fixedD,fixedR;
  while(!final){
    final=take(1);
    let kind=take(2),lit,dist;
    if(!kind){
       at=(at+7)&~7;
       let m=take(16);
       if((m^take(16))!==65535||at+m*8>until||count+m>n)fail();
       out.set(bytes.subarray(at>>3,(at>>3)+m),count);
       at+=m*8;count+=m;continue;
    }
    if(kind===3)fail();
    if(kind===1){
       lit=fixedR||(fixedR=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8)));
       dist=fixedD||(fixedD=tree(new Uint8Array(32).fill(5)));
    }else{
       let a=take(5)+257,b=take(5)+1,c=take(4)+4;
       if(a>286)fail();
       let lens=new Uint8Array(19),order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15];
       for(let i=0;i<c;i++)lens[order[i]]=take(3);
       let code=tree(lens),arr=[];
       while(arr.length<a+b){
          let s=symbol(code);
          if(s<16)arr.push(s);
          else{
             if(s===16&&!arr.length)fail();
             let v=s===16?arr[arr.length-1]:0,k=s===16?3+take(2):s===17?3+take(3):11+take(7);
             if(arr.length+k>a+b)fail();
             while(k--)arr.push(v);
          }
       }
       if(!arr[256])fail();
       lit=tree(arr.slice(0,a));dist=tree(arr.slice(a));
    }
    while(true){
        let id=symbol(lit);
        if(id<256){if(count>=n)fail();out[count++]=id;continue;}
        if(id===256)break;
        if(id>285)fail();
        id-=257;
        let k=runs[id]+take(id<8||id===28?0:(id>>2)-1);
        let d=symbol(dist);if(d>=30)fail();
        let offset=lengths[d]+take(d<4?0:(d>>1)-1);
        if(offset>count||count+k>n)fail();
        while(k--){out[count]=out[count-offset];count++;}
    }
  }
  if(count!==n||Math.ceil(at/8)!==end)fail();
  const crcTable=new Uint32Array(256);
  for(let j=0;j<256;j++){let v=j;for(let k=0;k<8;k++)v=(v&1)?(v>>>1)^0xedb88320:(v>>>1);crcTable[j]=v;}
  let crc=0xffffffff;
  for(let i=0;i<n;i++)crc=crcTable[(crc^out[i])&255]^(crc>>>8);
  if((~crc>>>0)!==view.getUint32(end,true))fail();
  return out;
}
async function n5Unpack(source){
 const bytes=source instanceof Uint8Array?source:new Uint8Array(source instanceof Blob?await source.arrayBuffer():source);
 if(typeof DecompressionStream!=='function')return n5UnpackScene(bytes);
 const stream=new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'));
 return new Uint8Array(await new Response(stream).arrayBuffer());
}
async function bodyBuffers(name){
  const source=await assetBlob('body-'+name);
  const p=await n5Unpack(source);
  const [n,t]=model[name],v=new Uint8Array(n*12),i16=new Int16Array(v.buffer);
  if(p.length!==v.length+t*12)throw Error('不完整的模型数据');
  for(let i=0;i<12;i++)for(let j=0;j<n;j++)v[12*j+i]=p[n*i+j];
  for(let j=6;j<i16.length;j+=6){
    i16[j]+=i16[j-6];i16[j+1]+=i16[j-5];i16[j+2]+=i16[j-4];
  }
  const jaw=model.jaw[name];
  for(let i=jaw[0];i<jaw[1];i++)v[12*i+11]=18;
  const f=t*3,k=v.length,tri=new Uint32Array(f);
  let last=0;
  for(let i=0;i<f;i++){
    const z=p[k+i]|(p[k+f+i]<<8)|(p[k+f*2+i]<<16)|(p[k+f*3+i]<<24);
    last+=(z>>>1)^(-(z&1));tri[i]=last;
  }
  return {v,tri};
}
const uniforms=['uBank','uWay','uSnow','uBookA','uBookB','uGrove','uBlossom','uSnowGrove','uHearth','uSnowHearth','uBreeze','uVapour','uSwatch','uDepth','uRidge','uOrchard','uRime','uWild','uDrift','uZenith','uAbove','uFrost','uFoothills','uFlowers','uRye','uBriar'];
class Brush {
  constructor(surface){
    this.canvas=surface;
    const config={alpha:false,antialias:window.N5Display.antialias,depth:true,powerPreference:'high-performance',preserveDrawingBuffer:false};
    const g=this.g=surface.getContext('webgl2',{...config,failIfMajorPerformanceCaveat:true})||
      surface.getContext('webgl2',{...config,antialias:false});
    if(!g)throw Error('请开启浏览器的图形加速和 WebGL 2');
    const ext=g.getExtension('WEBGL_debug_renderer_info');
    this.gpu=ext?g.getParameter(ext.UNMASKED_RENDERER_WEBGL):'';
    this.soft=/llvmpipe|SwiftShader|Microsoft Basic Render|virtualbox|software/i.test(this.gpu);
    this.small=/iPad|iPhone|Android|Mobile/i.test(navigator.userAgent);
    this.maxSize=Math.min(g.getParameter(g.MAX_RENDERBUFFER_SIZE),g.getParameter(g.MAX_TEXTURE_SIZE),...g.getParameter(g.MAX_VIEWPORT_DIMS));
    this.budget=1;this.frames=0;this.span=0;this.fineSheets=0;
    this.programs={};this.pool=new Map();this.pending=new Map();
    this.images={};this.books=[];this.quality='auto';
    if(g.getParameter(g.MAX_COMBINED_TEXTURE_IMAGE_UNITS)<uniforms.length)throw Error('纹理通道不足');
    this.parallel=g.getExtension('KHR_parallel_shader_compile');
    this.scrap=this.texture(12,g.NEAREST);
    const dyes=new Uint8Array(2048);
    model.inks.forEach((row,i)=>{dyes.set(row.slice(0,4),4*i);dyes.set(row.slice(4),1024+4*i);});
    g.texImage2D(g.TEXTURE_2D,0,g.RGBA8,256,2,0,g.RGBA,g.UNSIGNED_BYTE,dyes);
    this.side=Math.min(this.maxSize,this.soft?768:2048);
    this.shade=g.createFramebuffer();
    g.bindFramebuffer(g.FRAMEBUFFER,this.shade);
    this.atlas=this.texture(13,g.NEAREST);
    g.texImage2D(g.TEXTURE_2D,0,g.DEPTH_COMPONENT24,this.side,this.side,0,g.DEPTH_COMPONENT,g.UNSIGNED_INT,null);
    g.framebufferTexture2D(g.FRAMEBUFFER,g.DEPTH_ATTACHMENT,g.TEXTURE_2D,this.atlas,0);
    g.drawBuffers([g.NONE]);g.readBuffer(g.NONE);this.checkFB();
    this.bind(13,null);
    this.dot=g.createFramebuffer();
    g.bindFramebuffer(g.FRAMEBUFFER,this.dot);
    const depth=g.createRenderbuffer();g.bindRenderbuffer(g.RENDERBUFFER,depth);
    g.renderbufferStorage(g.RENDERBUFFER,g.DEPTH_COMPONENT24,1,1);
    g.framebufferRenderbuffer(g.FRAMEBUFFER,g.DEPTH_ATTACHMENT,g.RENDERBUFFER,depth);
    const sample=this.texture(0,g.NEAREST);
    g.texImage2D(g.TEXTURE_2D,0,g.RGBA8,1,1,0,g.RGBA,g.UNSIGNED_BYTE,null);
    g.framebufferTexture2D(g.FRAMEBUFFER,g.COLOR_ATTACHMENT0,g.TEXTURE_2D,sample,0);
    this.checkFB();g.bindFramebuffer(g.FRAMEBUFFER,null);
    this.ground=new Orchard();
    this.plants=g.createVertexArray();g.bindVertexArray(this.plants);
    this.cels=g.createBuffer();g.bindBuffer(g.ARRAY_BUFFER,this.cels);
    g.bufferData(g.ARRAY_BUFFER,this.ground.samples.byteLength,g.DYNAMIC_DRAW);
    for(let i=0;i<CEL_SIZE/4;i++){
      g.enableVertexAttribArray(i);g.vertexAttribPointer(i,4,g.FLOAT,false,4*CEL_SIZE,16*i);
      g.vertexAttribDivisor(i,1);
    }
    g.bindVertexArray(null);
    g.blendFunc(g.SRC_ALPHA,g.ONE_MINUS_SRC_ALPHA);
    // Queue all shader links first. PNG decoding and model decompression can
    // proceed while the driver compiles the shaders in the background.
    this.make('land','paperVertex','camera shadow pigment horizon');
    this.make('main','camera joint shapeVertex','camera lighting shadow shapeFragment');
    this.make('cells','camera celVertex','camera pigment celFragment');
    this.make('depth','camera joint depthVertex','depthFragment');
    this.make('pick','camera joint pickVertex','pickFragment');
    if(this.soft)this.make('frame','paperVertex','frameFragment');
    this.active=0;
    g.flush();
  }
  finishPrograms(){
    const g=this.g;
    for(const [key,pg] of Object.entries(this.programs)){
      const {id:p,u}=pg;
      if(!g.getProgramParameter(p,g.LINK_STATUS)){
        const note=g.getAttachedShaders(p).map(s=>g.getShaderInfoLog(s)).join(' ');
        throw Error(key+' '+note+' '+g.getProgramInfoLog(p));
      }
      const count=g.getProgramParameter(p,g.ACTIVE_UNIFORMS);
      for(let i=0;i<count;i++){
        const name=g.getActiveUniform(p,i).name;
        u[name.replace(/\[0\]$/,'')]=g.getUniformLocation(p,name);
      }
      g.useProgram(pg.id);
      for(let i=0;i<uniforms.length;i++)if(pg.u[uniforms[i]])g.uniform1i(pg.u[uniforms[i]],i);
      if(pg.u.uRects)g.uniform4fv(pg.u.uRects,rectangles);
      if(pg.u.uTracks)g.uniform4fv(pg.u.uTracks,model.imprints);
    }
  }
  checkFB(){
    const g=this.g;
    if(g.checkFramebufferStatus(g.FRAMEBUFFER)!==g.FRAMEBUFFER_COMPLETE)throw Error('图形缓冲区不完整');
  }
  make(key,vertex,fragment){
    const g=this.g,p=g.createProgram();
    const option=this.soft?'#define SOFTWARE\n':'';
    function make(type,program){
      const s=g.createShader(type);
      let lines=program.split(' ').map(k=>{if(!parts[k])throw Error(k);return parts[k];}).join('\n');
      const header='#version 300 es\nprecision highp float;\nprecision highp int;\nprecision highp sampler2D;\n';
      g.shaderSource(s,header+option+lines);g.compileShader(s);
      g.attachShader(p,s);g.deleteShader(s);
    }
    make(g.VERTEX_SHADER,vertex);make(g.FRAGMENT_SHADER,fragment);g.linkProgram(p);
    this.programs[key]={id:p,u:{}};
  }
  bind(index,k){
    const g=this.g;g.activeTexture(g.TEXTURE0+index);g.bindTexture(g.TEXTURE_2D,k);
  }
  texture(slot,filter){
    const g=this.g,t=g.createTexture();this.bind(slot,t);
    g.texParameteri(g.TEXTURE_2D,g.TEXTURE_MIN_FILTER,filter);
    g.texParameteri(g.TEXTURE_2D,g.TEXTURE_MAG_FILTER,filter);
    for(const p of [g.TEXTURE_WRAP_S,g.TEXTURE_WRAP_T])g.texParameteri(g.TEXTURE_2D,p,g.CLAMP_TO_EDGE);
    return t;
  }
  bindBook(slot,tex){
    const g=this.g;g.activeTexture(g.TEXTURE0+slot);g.bindTexture(g.TEXTURE_2D_ARRAY,tex);
  }
  book(index,layer,image,books){
    // Four paintings share the same paper size and are sampled in exactly
    // the same coordinates. One array per stretch keeps the sampler count low.
    const g=this.g;
    let b=books[index];
    const w=image.naturalWidth||image.width,h=image.naturalHeight||image.height;
    if(!b){
      b=books[index]={w,h,tex:g.createTexture(),filled:0};
      this.bindBook(3,b.tex);
      g.texStorage3D(g.TEXTURE_2D_ARRAY,1+Math.floor(Math.log2(Math.max(w,h))),g.RGBA8,w,h,4);
      const p=(key,value)=>g.texParameteri(g.TEXTURE_2D_ARRAY,key,value);
      p(g.TEXTURE_MIN_FILTER,g.LINEAR_MIPMAP_LINEAR);p(g.TEXTURE_MAG_FILTER,g.LINEAR);
      p(g.TEXTURE_WRAP_S,g.CLAMP_TO_EDGE);p(g.TEXTURE_WRAP_T,g.CLAMP_TO_EDGE);
    }
    if(w!==b.w||h!==b.h)throw Error('四季画稿尺寸需要相同');
    this.bindBook(3,b.tex);
    g.pixelStorei(g.UNPACK_PREMULTIPLY_ALPHA_WEBGL,false);
    g.texSubImage3D(g.TEXTURE_2D_ARRAY,0,0,0,layer,w,h,1,g.RGBA,g.UNSIGNED_BYTE,image);
    if(++b.filled===4)g.generateMipmap(g.TEXTURE_2D_ARRAY);
    return b.tex;
  }
  async image(id,primer=null,books=this.books){
    let file;
    if(primer){
      const [start,len]=data.primer[id];
      file=primer.slice(start,start+len,'image/webp');
    }else file=await assetBlob('cel-'+id);
    const index=SCENES.findIndex(group=>group.includes(id));
    let image,url;
    try{
      if(globalThis.createImageBitmap){
        const opts={premultiplyAlpha:index<0?'premultiply':'none',colorSpaceConversion:'none'};
        try{image=await createImageBitmap(file,opts);}catch(_){}
      }
      if(!image){
        url=URL.createObjectURL(file);
        image=new Image();image.src=url;await image.decode();
      }
      const g=this.g;
      g.pixelStorei(g.UNPACK_FLIP_Y_WEBGL,false);
      g.pixelStorei(g.UNPACK_COLORSPACE_CONVERSION_WEBGL,g.NONE);
      if(this.g.isContextLost()||this!==painter)throw Error('画面连接已变更');
      if(index!==-1)return this.book(index,SCENES[index].indexOf(id),image,books);
      const t=this.texture(0,g.LINEAR);
      g.pixelStorei(g.UNPACK_PREMULTIPLY_ALPHA_WEBGL,true);
      g.texImage2D(g.TEXTURE_2D,0,g.RGBA,g.RGBA,g.UNSIGNED_BYTE,image);
      g.generateMipmap(g.TEXTURE_2D);
      g.texParameteri(g.TEXTURE_2D,g.TEXTURE_MIN_FILTER,g.LINEAR_MIPMAP_LINEAR);
      if(id.endsWith('Way')){
        for(const p of [g.TEXTURE_WRAP_S,g.TEXTURE_WRAP_T])g.texParameteri(g.TEXTURE_2D,p,g.REPEAT);
      }
      if(id.endsWith('Way')||id==='MountainHay'||id==='Sunbank'){
        const aniso=g.getExtension('EXT_texture_filter_anisotropic');
        if(aniso&&!this.soft)g.texParameterf(g.TEXTURE_2D,aniso.TEXTURE_MAX_ANISOTROPY_EXT,Math.min(6,g.getParameter(aniso.MAX_TEXTURE_MAX_ANISOTROPY_EXT)));
      }
      const old=this.images[id];
      this.images[id]=t;
      if(old)g.deleteTexture(old);
      return t;
    }finally{if(url)URL.revokeObjectURL(url);image?.close?.();}
  }
  async geometry(key){
    if(this.pool.has(key))return this.pool.get(key);
    if(this.pending.has(key))return this.pending.get(key);
    const task=(async()=>{
      const {v,tri}=await bodyBuffers(key);
      if(this.g.isContextLost()||this!==painter)throw Error('画面连接已变更');
      const g=this.g,vao=g.createVertexArray();g.bindVertexArray(vao);
      const vb=g.createBuffer();g.bindBuffer(g.ARRAY_BUFFER,vb);g.bufferData(g.ARRAY_BUFFER,v,g.STATIC_DRAW);
      const eb=g.createBuffer();g.bindBuffer(g.ELEMENT_ARRAY_BUFFER,eb);g.bufferData(g.ELEMENT_ARRAY_BUFFER,tri,g.STATIC_DRAW);
      [g.SHORT,g.BYTE,g.UNSIGNED_BYTE].forEach((type,i)=>{
        g.enableVertexAttribArray(i);g.vertexAttribIPointer(i,3,type,12,[0,6,9][i]);
      });
      g.bindVertexArray(null);
      const info={vao,vb,eb,count:tri.length,detail:key};this.pool.set(key,info);return info;
    })();
    this.pending.set(key,task);
    try{return await task;}finally{this.pending.delete(key);}
  }
  async ready(progress){
    // Load all three meshes and the source paintings before the trip. One
    // model is drawn at a time. Reusing the VAOs avoids a scene restart.
    this.autoQuality=meshKeys[N5Display.rank];
    this.quality=this.autoQuality;
    progress(.025);
    for(const [i,key] of meshKeys.entries()){
      await this.geometry(key);progress(.06+i*.06);
    }
    const primary=this.pool.get(this.autoQuality);
    const primer=null;
    const sheets=data.pictures;
    this.count=0;
    let cursor=0;
    const paintWorker=async()=>{
      while(cursor<sheets.length){
        await this.image(sheets[cursor++],primer);
        progress(.18+.77*(++this.count/sheets.length));
      }
    };
    const stages=Array.from({length:this.small||this.soft?3:6},paintWorker);
    await Promise.all(stages);
    this.finishPrograms();
    this.mesh=primary;this.sketch=this.pool.get('draft');
    this.warmed=true;this.fineSheets=sheets.length;
    this.finished=new Set(sheets);progress(1.);
    this.resize();
  }
  participating(){return painter===this&&!this.g.isContextLost()&&!lost;}
  // A complete set of low-resolution cels is already on the GPU. Swap each
  // new seasonal array only once all four layers and mip levels are ready.
  // A network drop must not interrupt the journey, music or viewpoint.
  async polish(){
    if(!data.media||this.updating||!this.participating())return;
    this.updating=true;
    if(!this.finished)this.finished=new Set();
    if(!this.soft&&!this.warmed)this.warm('quick');
    const g=this.g,ids=this.finished;
    const todo=new Set(['Grove','HillWay','Hearth','Ridge','Breeze','Blossom','SnowGrove',
      'SnowWay','SnowHearth','Orchard','Rime',...data.pictures.filter(k=>!SCENES.some(b=>b.includes(k)))]);
    const fields=new Set([0,1,2,3,4,5]);
    const trySheet=async id=>{
      if(!this.participating()||ids.has(id))return;
      try{await this.image(id);ids.add(id);this.fineSheets=ids.size;}catch{}
    };
    const tryBook=async n=>{
      if(!this.participating()||ids.has(SCENES[n][0]))return;
      const tmp=[];
      try{
        for(const id of SCENES[n]){
          if(!this.participating())return;
          await this.image(id,null,tmp);
          await nextPaint();
        }
        if(!this.participating())return;
        const old=this.books[n];this.books[n]=tmp[n];g.deleteTexture(old.tex);
        for(const id of SCENES[n])ids.add(id);
        this.fineSheets=ids.size;
      }catch{if(tmp[n]&&this.participating())g.deleteTexture(tmp[n].tex);}
    };
    const paintings=async()=>{
      while(todo.size&&this.participating()&&navigator.onLine!==false){
        const id=todo.values().next().value;todo.delete(id);await trySheet(id);await nextPaint();
      }
    };
    const horizons=async()=>{
      while(fields.size&&this.participating()&&navigator.onLine!==false){
        const here=sim.leg;
        const zone=[here,(here+1)%6,(here+5)%6,...fields].find(n=>fields.has(n));
        fields.delete(zone);await tryBook(zone);
      }
    };
    try{await Promise.all([paintings(),paintings(),horizons()]);}
    finally{this.updating=false;}
    if(this.participating()&&this.fineSheets<data.pictures.length&&!this.retryOnce){
      this.retryOnce=true;setTimeout(()=>{if(this.participating())this.polish()},16000);
    }
  }
  async warm(key){
    if(this.warming||!this.participating())return;
    this.warming=true;
    try{
      const mesh=await this.geometry(key);
      if(!this.participating())return;
      this.warmed=true;
      if(this.quality!=='auto'||this.switching||this.limited)return;
      this.autoQuality=key;
      this.mesh=mesh;this.resize();refresh(true);
    }catch{this.retryAt=performance.now()+30000;}
    finally{this.warming=false;}
  }
  considerDetail(){
    if(!data.media||this.soft||this.quality!=='auto'||this.limited||this.warming||this.switching||this.autoQuality==='full')return;
    if(!this.warmed||performance.now()<(this.retryAt||0))return;
    // Let a zoomed inspection request the fine mesh. Small mobile devices
    // can still switch to it explicitly from the quality panel.
    const inspection=sim.camera.goal>1.62&&(!this.small||panorama.active||duet.linked);
    const desktop=!this.small&&!panorama.active&&!duet.linked&&this.fineSheets===data.pictures.length;
    if((inspection||desktop)&&!navigator.connection?.saveData)this.warm('full');
  }
  async setDetail(which){
    let key=which==='auto'?this.autoQuality:which;
    const n=++this.active;
    this.switching=true;
    try{
      const geometry=await this.geometry(key);
      if(n!==this.active||this!==painter||this.g.isContextLost())return;
      this.quality=which;this.mesh=geometry;this.resize();
    }finally{if(n===this.active)this.switching=false;}
  }
  resize(){
    const box=this.canvas.getBoundingClientRect();
    if(!box.width||!box.height)return;
    panorama.update();
    const ratio=panorama.ratio(this,box);
    const w=Math.round(ratio*box.width),h=Math.round(ratio*box.height);
    if(w!==this.canvas.width||h!==this.canvas.height){this.canvas.width=w;this.canvas.height=h;}
    this.ar=box.width/box.height;
    panorama.report(this);
  }
  use(pg,sim){
    const g=this.g,c=sim.camera,u=pg.u;
    g.useProgram(pg.id);
    if(u.uView)g.uniformMatrix3fv(u.uView,false,c.axes);
    if(u.uTime)g.uniform1f(u.uTime,sim.time);
    if(u.uEye)g.uniform3fv(u.uEye,c.eye);
    if(u.uLens)g.uniform4fv(u.uLens,c.optics);
    if(u.uPane)g.uniform2f(u.uPane,duet.width,duet.shift);
    if(u.uFrame)g.uniform2f(u.uFrame,c.dx,c.dy);
    if(u.uSunView)g.uniformMatrix3fv(u.uSunView,false,this.lightView);
    if(u.uJoints)g.uniformMatrix4fv(u.uJoints,false,sim.motion.joint);
    if(u.uMix)g.uniform4fv(u.uMix,sim.weather.current);
    return u;
  }
  // Software WebGL must not keep submitting three million faces every
  // frame. Keep its detailed pose at rest and move the landscape separately.
  still(sim,final){
    if(!this.soft||duet.linked)return false;
    const c=sim.camera, g=this.g;
    const stable=this.mesh!==this.sketch&&!sim.playing&&!sim.draggingMap&&sim.aimAt===null&&
      sim.weather.t>=1&&!c.spin&&c.locked&&Math.abs(c.yaw-c.heading)<.0002&&
      Math.abs(c.pitch-c.alt)<.0002&&Math.abs(c.zoom-c.goal)<.0004;
    if(!stable){
      this.since=null;this.rest=null;sim.hold=null;
      return false;
    }
    if(this.since==null)this.since=sim.time;
    if(!final&&sim.time-this.since<.24)return false;
    const w=g.drawingBufferWidth,h=g.drawingBufferHeight;
    if(!this.card||this.card.w!==w||this.card.h!==h){
      const last=this.card;
      if(last){g.deleteTexture(last.ink);g.deleteTexture(last.z);g.deleteFramebuffer(last.frame);}
      const frame=g.createFramebuffer(),ink=this.texture(12,g.NEAREST);
      g.texImage2D(g.TEXTURE_2D,0,g.RGBA8,w,h,0,g.RGBA,g.UNSIGNED_BYTE,null);
      const z=this.texture(13,g.NEAREST);
      g.texImage2D(g.TEXTURE_2D,0,g.DEPTH_COMPONENT24,w,h,0,g.DEPTH_COMPONENT,g.UNSIGNED_INT,null);
      g.bindFramebuffer(g.FRAMEBUFFER,frame);
      g.framebufferTexture2D(g.FRAMEBUFFER,g.COLOR_ATTACHMENT0,g.TEXTURE_2D,ink,0);
      g.framebufferTexture2D(g.FRAMEBUFFER,g.DEPTH_ATTACHMENT,g.TEXTURE_2D,z,0);
      this.checkFB();g.bindFramebuffer(g.FRAMEBUFFER,null);
      this.card={frame,ink,z,w,h};this.rest=null;
    }
    const key=[sim.distance,c.part,...c.target,c.heading,c.alt,c.goal,c.ar,c.dx,c.dy,sim.weather.target,this.mesh.detail].join('|');
    if(key!==this.rest?.key){
      this.rest={key,index:0,done:false};
      sim.hold=sim.time;
    }
    return true;
  }
  layDown(sim,finish){
    const x=this.rest,g=this.g;
    if(!x.done){
      g.bindFramebuffer(g.FRAMEBUFFER,this.card.frame);
      if(!x.index){
        g.clearColor(0,0,0,0);
        g.clear(g.COLOR_BUFFER_BIT|g.DEPTH_BUFFER_BIT);
      }
      // Break up a long redraw, so a drag can immediately cancel the work.
      const count=finish?this.mesh.count-x.index:Math.min(this.mesh.count-x.index,3*204800);
      this.actor(this.mesh,x.index,count);
      x.index+=count;
      g.bindFramebuffer(g.FRAMEBUFFER,null);
      x.done=x.index===this.mesh.count;
    }
    if(!x.done){this.actor(this.sketch);return;}
    this.use(this.programs.frame,sim);
    this.bind(12,this.card.ink);this.bind(13,this.card.z);
    g.drawArrays(g.TRIANGLES,0,3);
  }
  actor(mesh=this.mesh,start=0,count=mesh.count){
    const g=this.g;
    g.bindVertexArray(mesh.vao);
    g.drawElements(g.TRIANGLES,count,g.UNSIGNED_INT,start*4);
    g.bindVertexArray(null);
  }
  pick(sim,x,y){
    const g=this.g,w=g.drawingBufferWidth,h=g.drawingBufferHeight;
    g.bindFramebuffer(g.FRAMEBUFFER,this.dot);g.viewport(0,0,1,1);
    g.disable(g.BLEND);g.enable(g.DEPTH_TEST);g.depthMask(true);
    g.clearColor(0.,0.,0.,0.);g.clear(g.COLOR_BUFFER_BIT|g.DEPTH_BUFFER_BIT);
    const u=this.use(this.programs.pick,sim);
    g.uniform4f(u.uScan,x*2-1,y*2-1,w,h);
    if(sim.hold!=null&&u.uTime)g.uniform1f(u.uTime,sim.hold);
    this.actor(this.mesh);
    const b=new Uint8Array(4);
    g.readPixels(0,0,1,1,g.RGBA,g.UNSIGNED_BYTE,b);
    g.bindFramebuffer(g.FRAMEBUFFER,null);g.viewport(0,0,w,h);
    if(!b[3])return null;
    return {point:vadd(sim.camera.eye,scale(sim.camera.ray(duet.globalX(x),y),b[0]+b[1]/256)),bone:b[2]};
  }
  paint(sim,final=false){
    const parked=this.still(sim,final);
    const g=this.g,c=sim.camera,a=sim.weather.current,p=this.programs;
    let light=norm([.253,-.969,.827-.082*a[2]-.081*a[3]+.115*a[1]]);
    const down=scale(light,-1),across=norm(cross(down,[0,0,1]));
    this.lightView=mat3(across,cross(across,down),down);
    const season=(s,b,c,d)=>s*a[0]+b*a[1]+c*a[2]+d*a[3];
    g.depthMask(true);g.disable(g.BLEND);g.enable(g.DEPTH_TEST);
    this.bind(13,null);g.bindFramebuffer(g.FRAMEBUFFER,this.shade);
    g.viewport(0,0,this.side,this.side);g.clear(g.DEPTH_BUFFER_BIT);
    if(!this.soft){this.use(p.depth,sim);this.actor();}
    g.bindFramebuffer(g.FRAMEBUFFER,null);
    const width=g.drawingBufferWidth,height=g.drawingBufferHeight;
    g.viewport(0,0,width,height);g.clear(g.DEPTH_BUFFER_BIT);
    g.disable(g.DEPTH_TEST);
    const h=sim.meter/SPAN,i=Math.floor(h),j=(i+1)%6;
    const papers=['Sunbank','HillWay','SnowWay',null,null,'Grove','Blossom','SnowGrove','Hearth','SnowHearth','Breeze','SoftPlume'];
    for(let n=0;n<papers.length;n++)if(papers[n])this.bind(n,this.images[papers[n]]);
    this.bindBook(3,this.books[i].tex);this.bindBook(4,this.books[j].tex);
    this.bind(12,this.scrap);this.bind(13,this.atlas);
    this.bind(14,this.images.Ridge);this.bind(15,this.images.Orchard);
    this.bind(16,this.images.Rime);this.bind(17,this.images.Wild);this.bind(18,this.images.Drift);
    this.bind(19,this.images.Zenith);this.bind(20,this.images.Airborne);this.bind(21,this.images.Frost);
    this.bind(22,this.images.MountainHay);
    this.bind(23,this.images.Fieldnotes);this.bind(24,this.images.Tallgrass);this.bind(25,this.images.BriarRose);
    const k=this.use(p.land,sim);
    g.uniform3fv(k.uFoot,sim.motion.feet);
    g.uniform1f(k.uMeter,sim.meter);
    g.uniform1f(k.uShade,season(.627,.665,.681,.533));
    g.uniform4f(k.uPlace,i,j,h-i,sim.meter);
    g.uniform1i(k.uLayers,4);
    const paperHeight=duet.linked&&duet.peerHeight?Math.min(height,duet.peerHeight):height;
    g.uniform1f(k.uLod,clamp(Math.log2(1400/(paperHeight*c.focal)),0,2));
    g.uniform1f(k.uPaperStart,duet.linked&&duet.shift>0?Math.round(width*duet.shift/duet.width):0);
    g.drawArrays(g.TRIANGLES,0,3);
    g.enable(g.DEPTH_TEST);
    const u=this.use(p.main,sim);
    g.uniform3fv(u.uLight,light);
    g.uniform1f(u.uClose,1.);
    g.uniform3f(u.uAir,1.,season(.849,.841,.606,.806),season(.604,.534,.391,.789));
    g.uniform4f(u.uWeather,season(1.386,1.63,1.357,1.153),season(.934,.916,.827,1.03),
       season(.027,.023,.029,.046)*(1.-.88*ramp(1.1,2.8,c.zoom)),season(.835,.944,.19,.96));
    g.uniform1f(u.uHour,season(.0,.0,.316,.873));
    if(parked){
      if(u.uTime)g.uniform1f(u.uTime,sim.hold);
      this.layDown(sim,final);
    }else this.actor(this.mesh);
    // Projected cels compare to the depth of the real mesh, but never
    // write scene depth. They are sorted from horizon to foreground.
    g.enable(g.BLEND);g.depthMask(false);
    const v=this.use(p.cells,sim);
    g.uniform3f(v.uInk,1.01,season(.981,.956,.857,.944),season(.904,.862,.758,.989));
    const n=this.ground.fill(sim);
    g.bindVertexArray(this.plants);
    g.bindBuffer(g.ARRAY_BUFFER,this.cels);
    g.bufferSubData(g.ARRAY_BUFFER,0,this.ground.samples,0,n*CEL_SIZE);
    g.drawArraysInstanced(g.TRIANGLE_STRIP,0,4,n);
    g.bindVertexArray(null);
    g.disable(g.BLEND);g.depthMask(true);
    this.lastCount=n;
  }
}
// The sounds are dry one-shots in a single local PCM bank. The contacts use
// the exact stride phases encoded for the claws, footmarks and dust. There
// is no free-running footstep clock, even while the camera is below the road.
class Footfalls {
  constructor(owner){
    this.owner=owner;this.key='wayfarer/steps/1';
    this.level=52;this.muted=false;
    this.buffer=null;this.ctx=null;this.error='';
    this.active=new Set();this.motor=null;
    this.lastHit=this.lastPuff=this.lastUpdate=-Infinity;
    try{
      const pref=JSON.parse(localStorage.getItem(this.key));
      if(pref&&Number.isFinite(pref.level)){
        this.level=clamp(pref.level,0,100);this.muted=!!pref.muted;
      }
    }catch{}
    $('stepMute').onclick=()=>this.toggle();
    $('stepLevel').oninput=e=>{this.level=+e.target.value;this.muted=false;this.apply();};
  }
  get volume(){return this.muted?0:this.level*.01;}
  get live(){return !!this.motor&&this.ctx.state==='running'&&!!this.volume;}
  toggle(){
    this.muted=this.volume>0;
    if(!this.muted)this.level=this.level||52;
    this.apply();
  }
  apply(){
    if(!this.volume)this.rest();
    else this.owner.open(true);
    if(this.output){
      const g=this.output.gain,t=this.ctx.currentTime;
      g.cancelScheduledValues(t);
      g.setTargetAtTime(this.volume,t,.012);
    }
    try{localStorage.setItem(this.key,JSON.stringify({level:this.level,muted:this.muted}));}catch{}
    this.owner.display();
  }
  display(){
    const off=this.volume===0;
    const state=off?'已静音':this.error?this.error:!this.ctx||this.ctx.state!=='running'?'轻点开启':
      !this.buffer?'准备中':this.motor?'随步播放':'等待启程';
    $('stepLevel').value=Math.round(this.volume*100);
    $('stepMute').setAttribute('aria-label',off?'开启行走音效':'静音行走音效');
    $('stepMute').setAttribute('aria-pressed',String(!off));
    $('stepGlyph').setAttribute('href',off?'#silent':'#soundOn');
    update('stepPercent',Math.round(this.volume*100)+'%');
    update('stepState',state);
    return state;
  }
  async attach(c,destination){
    this.ctx=c;
    try{
      this.output=c.createGain();this.output.gain.value=this.volume;
      this.output.connect(destination);
      this.tone=c.createBiquadFilter();
      this.tone.type='lowpass';this.tone.frequency.value=6500;this.tone.Q.value=-3.4;
      this.tone.connect(this.output);
      const bytes=await (await assetBlob('mechanism')).arrayBuffer();
      const bank=await c.decodeAudioData(bytes);
      for(const [start,duration] of Object.values(data.sounds)){
        if(start<0||duration<=0||start+duration>bank.duration)throw Error('Bad cue');
      }
      this.buffer=bank;
    }catch{this.error='音效不可用';}
    this.owner.display();
  }
  voice(name,gain,ratio,pan,loop=false){
    const c=this.ctx,t=c.currentTime;
    const source=c.createBufferSource(),shape=c.createGain();
    const [start,len]=data.sounds[name];
    const side=c.createStereoPanner?.();
    source.buffer=this.buffer;
    source.playbackRate.value=ratio;
    source.connect(shape);
    if(side){
      side.pan.value=pan;
      shape.connect(side);side.connect(this.tone);
    }else shape.connect(this.tone);
    const voice={source,shape,side};
    source.onended=()=>{
      source.disconnect();shape.disconnect();side?.disconnect();
      this.active.delete(voice);
    };
    this.active.add(voice);
    if(loop){
      shape.gain.value=0;
      shape.gain.setTargetAtTime(gain,t,.086);
      source.loop=true;source.loopStart=start;source.loopEnd=start+len;
      source.start(t,start);
    }else{
      // Each edit is tapered at both ends, including the latch releases.
      shape.gain.value=gain;
      source.start(t,start,len);
    }
    return voice;
  }
  rest(){
    if(!this.motor&&!this.active.size)return;
    const t=this.ctx.currentTime;
    this.motor=null;
    for(const {source,shape} of this.active){
      const a=shape.gain;
      a.cancelScheduledValues(t);
      a.setTargetAtTime(0,t,.012);
      source.stop(this.ctx.state==='running'?t+.068:t);
    }
    this.active.clear();this.lastUpdate=this.lastHit=-Infinity;
    this.owner.display();
  }
  position(s,i){
    const foot=s.motion.feet.subarray(i*3,i*3+3);
    const v=minus(foot,s.camera.eye),d=Math.hypot(...v);
    // Pan in the listener's frame. Left and right exchange as the observer
    // walks round the machine, and the closer legs take the foreground.
    const side=dot(v,s.camera.right);
    return {pan:clamp(side/(10.+.213*d),-.92,.92),weight:1.31-.68*ramp(13.,141.,d)};
  }
  wheel(s){
    const at=this.ctx.currentTime;
    if(at-this.lastUpdate<.059)return;
    this.lastUpdate=at;
    const near=1.-ramp(18,137,s.camera.distance);
    const rpm=Math.log2(s.rate);
    const level=(.063+.052*near)*(.99+.071*rpm);
    const speed=.962+.086*rpm;
    // Snow softens the high end. The motor changes pace in a narrow
    // register. A 16× view must not raise the engine pitch four octaves.
    const cutoff=(4640+6350*near)*(1.-.36*s.weather.current[3]);
    this.tone.frequency.setTargetAtTime(cutoff,at,.079);
    if(!this.motor){
      this.motor=this.voice('motor',level,speed,0,true);
      this.owner.display();
    }else{
      this.motor.shape.gain.setTargetAtTime(level,at,.086);
      this.motor.source.playbackRate.setTargetAtTime(speed,at,.14);
    }
  }
  trigger(s,foot,cycle,landing){
    const n=cycle*4+[3,1,0,2][foot];
    const random=randomSeed((Math.imul(n,1339709)^0x8d930f77)>>>0);
    const {pan,weight}=this.position(s,foot);
    const faster=Math.max(0,Math.log2(s.rate));
    const snow=s.weather.current[3],soft=1.-.162*snow;
    const pitch=(foot<2?.886:.978)*(.948+.117*random())*(1.+.045*faster);
    if(!landing){
      if(s.rate>2||random()>.64)return;
      const joint='lift'+Math.floor(random()*4);
      this.voice(joint,(.077+.031*random())*weight,pitch,pan*.88);
      return;
    }
    // Faster viewing still picks real contacts. Coalesce neighbouring
    // strikes above 2× instead of queuing a machine-gun burst.
    if(s.rate>2&&s.time-this.lastHit<.147+.044*random())return;
    this.lastHit=s.time;
    const strength=(foot<2?.493:.413)*weight*(.848+.268*random())*soft;
    const which=mod(n*3+Math.floor(cycle*.5)+Math.floor(random()*3),8);
    this.voice('plant'+which,strength/(1.+.123*faster),pitch,pan);
    if((n+7)%5===0&&s.time-this.lastPuff>=2.5){
      this.lastPuff=s.time;
      const steam=['puff','vent','valve'][Math.floor(random()*3)];
      this.voice(steam,.123*weight,pitch,pan*.55);
    }
  }
  tick(s){
    if(!this.buffer||!this.volume||!this.owner.ready||this.owner.companion||document.hidden||this.ctx.state!=='running'||
      !s.playing||s.aimAt!==null||s.draggingMap||s.walkedFrom===null){
      this.rest();return;
    }
    this.wheel(s);
    const from=s.walkedFrom/STEP,to=s.distance/STEP;
    if(to<=from)return;
    let last=-Infinity,contact=-1,number=0;
    for(let i=0;i<4;i++){
      const phase=model.imprints[i*12+2];
      // Lift starts 35.5% of a stride before the next contact. Trigger by
      // interval crossing, so a skipped frame can't miss a normal step.
      const up=Math.floor(to+phase+.355);
      if(up>Math.floor(from+phase+.355))this.trigger(s,i,up,false);
      const land=Math.floor(to+phase);
      if(land>Math.floor(from+phase)&&land-phase>last){
        last=land-phase;contact=i;number=land;
      }
    }
    if(contact>=0)this.trigger(s,contact,number,true);
  }
}
// These are two encodings of the user's single supplied audio track.
// The AAC track is a stream copy. Keep both files intact and loop between
// the quiet shoulders, leaving the five-second video tail outside playback.
class Score {
  constructor(){
    this.key='wayfarer/score/1';
    this.start=.1;this.end=148.35;
    this.offset=0;this.began=0;this.enabled=true;this.muted=false;this.level=48;
    this.context=null;this.source=null;this.buffer=null;this.pending=null;
    this.ready=false;this.error='';this.activated=false;this.dragging=false;
    try{
      const pref=JSON.parse(localStorage.getItem(this.key));
      if(pref&&typeof pref.enabled==='boolean'){
        this.enabled=pref.enabled;this.muted=!!pref.muted;
        if(Number.isFinite(pref.level))this.level=clamp(pref.level,0,100);
      }
    }catch{} // Private windows may not offer file-origin storage.
    this.steps=new Footfalls(this);
    this.hands();
    this.display();
  }
  persist(){
    try{
      const {enabled,muted,level}=this;
      localStorage.setItem(this.key,JSON.stringify({enabled,muted,level}));
    }catch{}
  }
  get length(){return this.end-this.start;}
  get position(){
    return this.source?mod(this.offset+this.context.currentTime-this.began,this.length):this.offset;
  }
  get live(){return !!this.source&&this.context.state==='running';}
  get pausedByPage(){return document.hidden||!this.ready||!this.enabled||this.companion;}
  listenFromHost(active){
    this.companion=active;
    if(active){this.steps.rest();this.park();}
    else this.open();
    this.display();
  }
  get volume(){return this.muted?0:this.level/100;}
  showTime(){
    if($('music').hidden)return;
    const str=x=>Math.floor(x/60)+':'+String(Math.floor(x%60)).padStart(2,'0');
    const p=this.dragging?Number($('musicSeek').value):this.position;
    if(!this.dragging)$('musicSeek').value=p;
    $('musicSeek').setAttribute('aria-valuetext',str(p)+' / '+str(this.length));
    update('musicClock',str(p)+' / '+str(this.length));
  }
  display(){
    const on=this.live,silent=this.volume===0;
    const waiting=this.enabled&&!on&&!this.error;
    const state=this.error||(waiting?(this.pending?'正在准备':'轻点播放'):!on?'已暂停':silent?'已静音':'播放中');
    const footState=this.steps.display();
    const needsInput=this.steps.volume&&this.context?.state==='suspended';
    $('musicButton').dataset.state=waiting||needsInput?'waiting':on&&!silent||this.steps.live?'on':'off';
    $('musicButton').setAttribute('aria-label','背景音乐，'+state+'。行走音效，'+footState);
    $('musicGlyph').setAttribute('href',silent&&!this.steps.volume?'#silent':'#note');
    $('musicPlay').setAttribute('aria-label',on?'暂停音乐':'播放音乐');
    $('musicAction').setAttribute('href',on?'#stop':'#playNote');
    $('volumeGlyph').setAttribute('href',silent?'#silent':'#soundOn');
    $('musicMute').setAttribute('aria-label',silent?'取消静音':'静音');
    $('musicLevel').value=this.volume*100;
    update('musicPercent',Math.round(this.volume*100)+'%');
    update('musicState',state);
    this.showTime();
  }
  async read(){
    for(const ext of ['m4a','opus']){
      try{
        const bytes=await (await assetBlob('score-'+ext)).arrayBuffer();
        const buf=await this.context.decodeAudioData(bytes);
        if(buf.duration<=this.start+.1)continue;
        this.codec=ext;this.buffer=buf;this.end=Math.min(this.end,buf.duration);
        $('musicSeek').max=this.length;
        return;
      }catch{} // An Opus copy covers browsers without a system AAC decoder.
    }
    throw Error('audio decode');
  }
  apply(){
    if(!this.output)return;
    const param=this.output.gain,t=this.context.currentTime;
    param.cancelScheduledValues(t);
    param.setTargetAtTime(this.volume,t,.016);
  }
  park(){
    if(!this.source)return;
    this.offset=this.position;
    const playing=this.source,envelope=this.envelope;
    const t=this.context.currentTime;
    this.source=null;
    if(this.context.state==='running'){
      envelope.gain.cancelScheduledValues(t);
      envelope.gain.setTargetAtTime(0,t,.006);
      playing.stop(t+.035);
    }else playing.stop();
  }
  play(){
    if(this.pausedByPage||!this.context||this.context.state!=='running'||this.source||this.error)return;
    if(!this.buffer){
      if(!this.pending){
        this.pending=this.read().catch(()=>{this.error='无法解码';}).finally(()=>{
          this.pending=null;this.play();this.display();
        });
        this.display();
      }
      return;
    }
    const c=this.context,src=c.createBufferSource(),shape=c.createGain();
    src.buffer=this.buffer;src.loop=true;src.loopStart=this.start;src.loopEnd=this.end;
    src.connect(shape);shape.connect(this.output);
    src.onended=()=>{src.disconnect();shape.disconnect();};
    this.began=c.currentTime;
    shape.gain.value=0;
    shape.gain.setTargetAtTime(1,this.began,.009);
    src.start(this.began,this.start+this.offset);
    this.source=src;this.envelope=shape;
    if(welcome&&$('notice').dataset.audio==='true'){
      if(this.activated)logStatus('');else update('notice',travelTip());
      delete $('notice').dataset.audio;
    }
    this.display();
  }
  open(gesture=false){
    if((!this.enabled&&!this.steps.volume)||document.hidden||(!gesture&&!this.ready))return;
    if(gesture)this.activated=true;
    try{
      if(!this.context){
        const Engine=window.AudioContext||window.webkitAudioContext;
        const c=this.context=new Engine({latencyHint:'interactive'});
        // The two faders are independent. The bus stays linear up to .80.
        // Round the loudest coincident transients if both are set to 100%.
        this.master=c.createWaveShaper();
        const curve=new Float32Array(4097);
        for(let i=0;i<curve.length;i++){
          const x=i/2048-1,y=Math.abs(x);
          curve[i]=y<=.80?x:Math.sign(x)*(.80+.195*Math.tanh((y-.80)/.195));
        }
        this.master.curve=curve;this.master.connect(c.destination);
        this.output=c.createGain();this.output.gain.value=this.volume;
        this.output.connect(this.master);
        this.steps.attach(c,this.master);
        c.onstatechange=()=>{
          if(c.state!=='running')this.steps.rest();
          this.play();this.display();
        };
      }
      // resume() must be called directly from a trusted input, before
      // awaiting file decoding. A blocked attempt cannot block the renderer.
      if((gesture||this.activated)&&this.context.state!=='running'){
        this.context.resume().then(()=>{this.play();this.display();}).catch(()=>this.display());
      }
      this.play();
    }catch{this.error='音频不可用';}
    this.display();
  }
  begin(){this.ready=true;this.open();}
  toggle(){
    this.error='';
    if(this.live||this.pending&&this.enabled){
      this.enabled=false;this.park();
    }else{
      this.enabled=true;
      if(!this.volume){this.muted=false;this.level=this.level||48;this.apply();}
      this.open(true);
    }
    this.persist();this.display();
  }
  seek(seconds){
    const p=clamp(seconds,0,this.length-.001);
    this.park();this.offset=p;
    if(this.enabled)this.open(true);
    this.showTime();
  }
  hands(){
    const activate=e=>{
      if(this.context?.state==='running'||(!this.enabled&&!this.steps.volume)||!e.isTrusted||e.target.closest?.('#musicPlay,#stepMute'))return;
      if(e.type==='keydown'&&(['m','s'].includes(e.key.toLowerCase())||e.altKey||e.metaKey||e.ctrlKey))return;
      this.open(true);
    };
    for(const key of ['pointerdown','pointerup','click','keydown','touchend']){
      document.addEventListener(key,activate,{capture:true,passive:true});
    }
    const background=()=>{
      if(document.hidden){this.steps.rest();this.park();}else this.open();
      this.display();
    };
    document.addEventListener('visibilitychange',background);
    window.addEventListener('pagehide',()=>{this.steps.rest();this.park();});
    window.addEventListener('pageshow',background);
    $('musicPlay').onclick=()=>this.toggle();
    $('musicMute').onclick=()=>{
      this.muted=this.volume>0;
      if(!this.muted)this.level=this.level||48;
      this.apply();this.persist();this.display();
    };
    $('musicLevel').oninput=e=>{
      this.level=+e.target.value;this.muted=false;
      this.apply();this.persist();this.display();
    };
    const slider=$('musicSeek');
    // Preview the playhead silently while dragging. A single release seeks
    // without repeatedly restarting the track at every pointer event.
    slider.oninput=()=>this.dragging?this.showTime():this.seek(+slider.value);
    slider.onpointerdown=e=>{this.dragging=true;slider.setPointerCapture(e.pointerId);};
    slider.onlostpointercapture=()=>{
      if(!this.dragging)return;
      this.dragging=false;this.seek(+slider.value);
    };
    setInterval(()=>this.showTime(),240);
  }
}
const canvas=$('world'),hud=$('hud'),sim=new Journey(),cam=sim.camera,weather=sim.weather;
const times=['暖春','盛夏','金秋','隆冬'],seals=['pink','leaves','gold','ice'];
const levels={auto:'默认',draft:'流畅',quick:'均衡',full:'高画质'};
const rates=[.5,1,2,4,8,16];
const groups=[...document.querySelectorAll('.panel')];
const triggers=[...document.querySelectorAll('[data-open]')];
let painter,previous=0,stopped=false,loaded=false,asking='',lost=false;
let noticeTimer=0,welcome=false,prevUI='';
const travelTip=()=>matchMedia('(pointer:coarse)').matches?'拖动环视　·　双指缩放　·　双击细看':'拖动环视　·　滚轮缩放　·　双击细看';
const score=new Score(),duet=new JoinedScreens();
const logStatus=(s,duration=2100)=>{
  const n=$('notice');clearTimeout(noticeTimer);n.textContent=s;n.hidden=!s;
  welcome=false;
  if(s&&duration)noticeTimer=setTimeout(()=>n.hidden=true,duration);
};
const smallIcon=(id,cl='ico')=>'<svg class="'+cl+'" aria-hidden="true"><use href="#'+id+'"/></svg>';
function update(id,text){
  const item=$(id);if(item.textContent!==String(text))item.textContent=text;
}
function press(el,state){el.setAttribute('aria-pressed',String(!!state));}
function refresh(force=false){
  if(!loaded||lost)return;
  const m=sim.meter,lap=sim.circuit;
  if(force)panorama.report(painter);
  const s=weather.current.indexOf(Math.max(...weather.current));
  const v=[sim.leg,lap,Math.floor(m),sim.rate,sim.playing,s,weather.mode,weather.target,cam.spin,cam.view,cam.alt,cam.goal,painter.quality,painter.mesh.detail,duet.level,sim.aimAt!==null].join('|');
  if($('route').hidden===false||force){
    const theta=m*TAU/LENGTH;
    $('pin').setAttribute('transform','translate('+(200+142*sin(theta))+' '+(135-96*cos(theta))+')');
    $('map').setAttribute('aria-valuenow',String(Math.round(m)));
    $('map').setAttribute('aria-valuetext',PLACES[sim.leg]+' '+Math.round(m)+' 米');
  }
  if(!force&&v===prevUI)return;
  prevUI=v;
  update('lap','第 '+(Math.max(0,lap)+1)+' 圈');
  update('meter',Math.floor(m).toLocaleString('zh-CN')+' m');
  update('place',PLACES[sim.leg]);
  for(let i=0;i<6;i++)$('post'+i).classList.toggle('here',i===sim.leg);
  const walking=sim.playing||sim.aimAt!==null;
  const pauseName=walking?'停步':'启程';
  $('walk').setAttribute('aria-label',pauseName);
  $('walk').dataset.tip=pauseName+' · 空格';
  $('feetIcon').setAttribute('href','#'+(walking?'stop':'steps'));
  update('walkLabel',pauseName);update('timeName',times[s]);
  $('emblemSeason').setAttribute('href','#'+seals[s]);
  $('season').setAttribute('aria-label',times[s]+' · '+(weather.mode===-1?'随机换季':'固定季节'));
  update('nature',weather.mode===-1?'随机':'固定');
  press($('auto'),weather.mode<0);
  update('autoText',weather.mode===-1?'行走时随机换季，点选季节可固定。':'已固定为'+times[weather.target]+'。选择随机换季即可恢复。');
  update('rateLabel',sim.rate+'×');
  update('timeLeft','走完一圈约需 '+(18/sim.rate>=2?+(18/sim.rate).toFixed(2)+' 分钟':Math.round(1080/sim.rate)+' 秒')+'。');
  press($('spin'),cam.spin);
  $('spin').dataset.tip=cam.spin?'停止环视 · R':'自动环视 · R';
  for(let i=0;i<4;i++)press($('climate'+i),weather.mode===i);
  for(let i=0;i<views.length;i++)press($('view'+i),cam.view===i);
  for(let i=0;i<rates.length;i++)press($('speed'+i),sim.rate===rates[i]);
  for(const grade of Object.keys(levels))press($('quality'+grade),painter.quality===grade);
  const detail=duet.level&&painter.pool.has(duet.level)?duet.level:painter.mesh.detail;
  const t=model[detail][1];
  update('gradeInfo',(duet.linked?'两屏 · ':'')+levels[detail]+' · '+canvas.width+' × '+canvas.height+' · '+(t/10000).toFixed(1)+' 万个三角面');
  $('zoomOut').disabled=cam.goal<=.4701;
  $('zoomIn').disabled=cam.goal>=13.999;
}
function openPanel(name='',returnFocus=false){
  if(name===asking)name='';
  const prev=asking;
  asking=name;
  if(name)logStatus('');
  for(const item of triggers){
    item.setAttribute('aria-expanded',String(name===item.dataset.open));
    if(!name&&returnFocus&&item.dataset.open===prev)item.focus({preventScroll:true});
  }
  for(const box of groups)box.hidden=box.id!==name;
  if(name==='music')score.display();
  if(name==='framing'){framing.display();$('framing').scrollTop=0;}
  if(name==='guide')panorama.tips(false);
  refresh(true);
}
function panels(){
  for(const t of triggers){
    t.setAttribute('aria-controls',t.dataset.open);
    t.onclick=()=>openPanel(t.dataset.open);
  }
  for(const box of groups){
    const b=document.createElement('button');
    b.className='dismiss';b.setAttribute('aria-label','收起');
    b.innerHTML=smallIcon('cross');b.onclick=()=>openPanel('',true);box.append(b);
  }
  function make(id,key,label,cb){
    const b=document.createElement('button');b.id=key;b.innerHTML=label;
    b.onclick=()=>{cb();refresh(true)};$(id).append(b);
  }
  for(let i=0;i<rates.length;i++){
    make('speeds','speed'+i,rates[i]+'×',()=>{
      sim.rate=rates[i];sim.aimAt=null;openPanel();
    });
  }
  for(let i=0;i<4;i++){
    make('seasons','climate'+i,smallIcon(seals[i],'badge')+times[i],()=>{
      weather.set(i);openPanel();
    });
  }
  for(const [i,v] of views.entries()){
    make('details','view'+i,'<span class="digit">'+i+'</span>'+v.name+'<em>'+v.tag+'</em>',()=>view(i));
  }
  for(const [i,s] of Object.entries(levels))make('grades','quality'+i,s,()=>N5Display.set({auto:'auto',draft:'8155',quick:'balanced',full:'full'}[i]));
  const labels={pace:'步速',info:'操作与画质 · ?',fullscreen:'全屏 · F',photo:'保存画面 · P',hideBar:'隐藏界面 · H',parts:'细看城堡',reset:'回到全景 · 0',zoomIn:'拉近 · +',zoomOut:'拉远 · −',spin:'自动环视 · R'};
  for(const [k,v] of Object.entries(labels))$(k).dataset.tip=v;
  document.addEventListener('pointerdown',e=>{
    if(asking&&!e.target.closest('.panel,[data-open]'))openPanel();
    if(welcome)logStatus('');
  },true);
  document.addEventListener('click',e=>{
    if(e.detail>0&&document.activeElement?.tagName==='BUTTON')document.activeElement.blur();
  });
  document.addEventListener('focusin',e=>{
    if(asking&&!e.target.closest('.panel,[data-open]'))openPanel();
  });
}
function toggleWalk(){
  if(sim.aimAt!==null){sim.aimAt=null;sim.playing=false;}
  else sim.playing=!sim.playing;
  if(!sim.playing)score.steps.rest();
  refresh(true);
}
function view(i){
  if(document.activeElement?.tagName==='BUTTON')document.activeElement.blur();
  cam.to(i);openPanel();refresh(true);
}
function spin(){cam.spin=!cam.spin;if(cam.spin)cam.view=-1;openPanel();refresh(true)}
function hide(v=!document.body.classList.contains('hidden')){
  openPanel();logStatus('');
  document.body.classList.toggle('hidden',v);
  hud.inert=v;
}
function orbitBy(x,y){if(!duet.control('orbit',x,y))cam.orbit(x,y);}
function zoomBy(f){if(!duet.control('zoom',f))cam.magnify(f);}
function moreOrLess(dir){zoomBy(Math.pow(1.245,dir));refresh(true)}
async function fullscreen(){
  try{
    if(document.fullscreenElement)await document.exitFullscreen();
    else await document.documentElement.requestFullscreen({navigationUI:'hide'});
  }catch{logStatus(panorama.active?'请使用车机浏览器的全屏或全景窗口。':'浏览器当前未开放全屏，请按 F11。');}
}
async function quality(level,automatic=false){
  if(!loaded||lost)return;
  if(!automatic)update('gradeInfo','正在切换模型精度…');
  try{await painter.setDetail(level);refresh(true);}
  catch{logStatus('模型载入失败，已保留上次设置。');refresh(true)}
}
function picture(){
  if(!loaded||lost)return;
  try{
    const wide=duet.linked;
    duet.save(blob=>{
      if(!blob){logStatus('未能保存画面');return;}
      const a=document.createElement('a'),url=URL.createObjectURL(blob);
      a.href=url;a.download=PLACES[sim.leg]+'·'+$('timeName').textContent+'-'+Date.now()+'.png';
      document.body.append(a);a.click();a.remove();
      setTimeout(()=>URL.revokeObjectURL(url),20000);logStatus(wide?'已保存双屏全景':'已保存无界面的画面');
    });
  }catch{logStatus('请在浏览器中允许下载图片。')}
}
function route(){
  const sheet=$('map');
  let held=null,last=0;
  const points=[];
  for(let i=0;i<6;i++){
    const t=TAU*i/6,x=200+142*sin(t),y=135-96*cos(t);
    const tx=200+169*sin(t),ty=135-125*cos(t)+5;
    points.push('<g id="post'+i+'"><circle class="stop" cx="'+x+'" cy="'+y+'" r="5.7"/><text x="'+tx+'" y="'+ty+'" text-anchor="middle">'+PLACES[i]+'</text></g>');
  }
  $('stations').innerHTML=points.join('');
  const angle=e=>{
    const p=new DOMPoint(e.clientX,e.clientY).matrixTransform(sheet.getScreenCTM().inverse());
    let x=(p.x-200)/142,y=(135-p.y)/96;
    if(Math.hypot(x,y)<.39)return null;
    return mod(Math.atan2(x,y),TAU)*LENGTH/TAU;
  };
  function change(e,first=false){
    const m=angle(e);if(m===null)return;
    let dest=last+short(m-last,LENGTH);
    if(first&&Math.abs(short(m,SPAN))<.078*SPAN&&Math.abs(short(m-sim.meter,LENGTH))>.017*SPAN)
      dest=Math.round(dest/SPAN)*SPAN;
    last=dest;
    sim.aimAt=last;
  }
  sheet.onpointerdown=e=>{
    if(held!==null||e.button!==0||angle(e)===null)return;
    held=e.pointerId;sheet.setPointerCapture(held);
    sim.draggingMap=true;last=sim.distance;change(e,true);
  };
  sheet.onpointermove=e=>{if(e.pointerId===held)change(e)};
  sheet.onpointerup=sheet.onpointercancel=sheet.onlostpointercapture=e=>{
    if(held===e.pointerId){sim.draggingMap=false;held=null;}
  };
  sheet.onkeydown=e=>{
    if(!['ArrowLeft','ArrowRight','ArrowUp','ArrowDown'].includes(e.key))return;
    e.stopPropagation();e.preventDefault();
    sim.aimAt=(sim.aimAt??sim.distance)+(['ArrowLeft','ArrowDown'].includes(e.key)?-1:1)*(e.shiftKey?SPAN:18.);
  };
}
function focusHere(x,y){
  if(!loaded||lost)return;
  const box=canvas.getBoundingClientRect();
  const scene=duet.picture||sim;
  const hit=duet.pick(scene,(x-box.left)/box.width,1.-(y-box.top)/box.height);
  if(!hit){if(!duet.control('home'))view(0);return;}
  if(!duet.control('focus',...hit.point,hit.bone))cam.lookAt(hit,scene.motion);
  refresh(true);
}
const heldKeys=new Set();
// A fast swipe on Android can suppress the next synthetic click even if
// a clean pointerdown/up both reach the button. Give the native action the
// first chance, then recover only a stationary, primary touch on that button.
function reliableButtons(){
  const pending=new Map();
  let active=null;
  hud.addEventListener('pointerdown',e=>{
    if(e.pointerType!=='touch'||!e.isPrimary||e.button!==0)return;
    const b=e.target.closest('button');
    active=b&&!b.disabled?{b,id:e.pointerId,x:e.clientX,y:e.clientY,start:performance.now()}:null;
  },true);
  hud.addEventListener('pointermove',e=>{
    if(active?.id===e.pointerId&&Math.hypot(e.clientX-active.x,e.clientY-active.y)>12)active=null;
  },true);
  hud.addEventListener('pointercancel',e=>{if(active?.id===e.pointerId)active=null;},true);
  hud.addEventListener('pointerup',e=>{
    if(!active||active.id!==e.pointerId)return;
    const a=active;active=null;
    if(performance.now()-a.start>550||Math.hypot(e.clientX-a.x,e.clientY-a.y)>12||
       !a.b.contains(document.elementFromPoint(e.clientX,e.clientY)))return;
    pending.set(a.id,a);
    a.retry=setTimeout(()=>{
      if(!pending.has(a.id)||a.b.disabled||hud.inert||document.hidden||
         !a.b.contains(document.elementFromPoint(a.x,a.y)))return;
      a.recovered=true;a.b.click();
    },86);
    setTimeout(()=>{if(pending.get(a.id)===a)pending.delete(a.id)},650);
  },true);
  hud.addEventListener('click',e=>{
    if(!e.isTrusted||!e.detail)return;
    const b=e.target.closest('button');
    const a=pending.get(e.pointerId)||[...pending.values()].reverse().find(x=>x.b===b);
    if(!a||a.b!==b)return;
    clearTimeout(a.retry);pending.delete(a.id);
    if(a.recovered){e.stopImmediatePropagation();e.preventDefault();}
  },true);
}
function hands(){
  reliableButtons();
  const touches=new Map();let pinching=null,pinchLength=0,lastTouch=0,tapX=0,tapY=0;
  const measure=()=>{
    const [a,b]=touches.values();
    return Math.max(5,Math.hypot(a.x-b.x,a.y-b.y));
  };
  canvas.addEventListener('pointerdown',e=>{
    if(!loaded||e.button!==0)return;
    if(document.activeElement instanceof HTMLElement)document.activeElement.blur();
    const t={x:e.clientX,y:e.clientY,t:performance.now(),drift:0};
    touches.set(e.pointerId,t);
    canvas.setPointerCapture(e.pointerId);
    if(touches.size===1){pinching=false;canvas.classList.add('drag');}
    if(touches.size===2){pinchLength=measure();pinching=true;}
  });
  canvas.addEventListener('pointermove',e=>{
    const a=touches.get(e.pointerId);if(!a)return;
    const x=e.clientX-a.x,y=e.clientY-a.y;
    a.x=e.clientX;a.y=e.clientY;a.drift+=Math.hypot(x,y);
    if(touches.size===2){
      const now=measure();zoomBy(now/pinchLength);pinchLength=now;
    }else if(touches.size===1&&a.drift>2){
      const d=PI/Math.max(410,Math.min(innerWidth,innerHeight)*.91);
      orbitBy(-x*d,y*d);
    }
  });
  const up=e=>{
    const a=touches.get(e.pointerId);if(!a)return;
    touches.delete(e.pointerId);
    if(touches.size===2)pinchLength=measure();
    if(!touches.size)canvas.classList.remove('drag');
    const now=performance.now();
    if(e.type==='pointerup'&&!pinching&&a.drift<7&&now-a.t<444){
      if(hud.inert){if(!duet.control('show'))hide(false);lastTouch=0;}
      else if(e.pointerType!=='mouse'){
        if(now-lastTouch<351&&Math.hypot(tapX-a.x,tapY-a.y)<32){focusHere(a.x,a.y);lastTouch=0;}
        else{lastTouch=now;tapX=a.x;tapY=a.y;}
      }
    }
  };
  for(const type of ['pointerup','pointercancel','lostpointercapture'])canvas.addEventListener(type,up);
  canvas.addEventListener('dblclick',e=>{
    if(!e.sourceCapabilities?.firesTouchEvents&&e.button===0)focusHere(e.clientX,e.clientY);
  });
  canvas.addEventListener('wheel',e=>{
    e.preventDefault();if(welcome)logStatus('');
    const dy=e.deltaY*(e.deltaMode===1?14:e.deltaMode===2?180:1);
    zoomBy(Math.exp(clamp(-dy*(e.ctrlKey?.0091:.00159),-.71,.71)));
  },{passive:false});
  window.addEventListener('keydown',e=>{
    if(e.metaKey||e.ctrlKey||e.altKey||!loaded||lost)return;
    if(welcome)logStatus('');
    if(e.key==='Escape'){
      if(hud.inert){if(!duet.control('show'))hide(false);}else openPanel('',true);
      return;
    }
    if(e.target.tagName==='INPUT'&&!['m','s'].includes(e.key.toLowerCase()))return;
    if(e.code==='Space'&&e.target.tagName==='BUTTON'&&e.target.matches(':focus-visible'))return;
    const k=e.key.toLowerCase();
    if(['ArrowRight','ArrowLeft','ArrowUp','ArrowDown'].includes(e.key)){e.preventDefault();heldKeys.add(e.key);return;}
    if(['+','='].includes(k)){moreOrLess(1);e.preventDefault();return;}
    if(['-','_'].includes(k)){moreOrLess(-1);e.preventDefault();return;}
    if(e.repeat)return;
    if(duet.secondary){
      if(k==='0'||k==='home'){e.preventDefault();duet.control('home');}
      if(k==='h')duet.control('toggle');
      if(k==='f')fullscreen();
      if(k==='p')picture();
      return;
    }
    if(e.code==='Space'){e.preventDefault();toggleWalk();}
    else if(/^[0-8]$/.test(k))view(+k);
    else if(k==='home'){e.preventDefault();view(0);}
    else if(k==='h')hide();
    else if(k==='r')spin();
    else if(k==='m')score.toggle();
    else if(k==='s'){
      score.steps.toggle();
      if($('music').hidden)logStatus(score.steps.volume?'行走音效已开启':'行走音效已静音',1200);
    }
    else if(k==='f')fullscreen();
    else if(k==='p')picture();
    else if(k==='?'||k==='/'){if(hud.inert)hide(false);openPanel('guide');}
  });
  window.addEventListener('keyup',e=>heldKeys.delete(e.key));
  const cancel=()=>{
    heldKeys.clear();touches.clear();pinching=false;lastTouch=0;
    canvas.classList.remove('drag');
  };
  window.addEventListener('blur',cancel);
  document.addEventListener('visibilitychange',cancel);
  window.addEventListener('resize',cancel,{passive:true});
  for(const [key,fn] of Object.entries({
    walk:toggleWalk,zoomOut:()=>moreOrLess(-1),zoomIn:()=>moreOrLess(1),
    spin,reset:()=>view(0),hideBar:()=>hide(true),hideMobile:()=>hide(true),
    fullscreen,photo:picture,takePhoto:picture,
    auto:()=>{weather.set(-1);openPanel();}
  }))$(key).onclick=fn;
  document.addEventListener('fullscreenchange',()=>{
    const yes=!!document.fullscreenElement;
    $('expandIcon').setAttribute('href',yes?'#exit':'#enter');
    $('fullscreen').dataset.tip=yes?'退出全屏 · F':'全屏 · F';
    $('fullscreen').setAttribute('aria-label',yes?'退出全屏':'全屏');
    painter.resize();
  });
  if(!document.fullscreenEnabled)$('fullscreen').hidden=true;
}
function adapt(dt){
  panorama.adapt(painter,dt);
  painter.considerDetail();
  if(!dt||painter.quality!=='auto'||painter.autoQuality==='draft'||cam.zoom>1.67||reduced)return;
  const pp=painter;
  pp.elapsed=(pp.elapsed||0)+dt;pp.ticks=(pp.ticks||0)+1;
  if(pp.elapsed<4.7)return;
  const fps=pp.ticks/pp.elapsed;pp.ticks=0;pp.elapsed=0;
  if(fps<18&&pp.autoQuality==='full'){pp.limited=true;pp.autoQuality='quick';quality('auto',true);}
  else if(fps<13&&pp.autoQuality==='quick'){pp.limited=true;pp.autoQuality='draft';quality('auto',true);}
}
function draw(ts){
  if(lost||!loaded||stopped)return;
  const dt=previous?clamp((ts-previous)/1000,0,.18):0;previous=ts;
  if(heldKeys.size){
    const on=k=>Number(heldKeys.has('Arrow'+k));
    orbitBy((on('Right')-on('Left'))*dt*1.25,(on('Up')-on('Down'))*dt*.98);
  }
  adapt(dt);
  framing.tick(dt);
  const scene=duet.linked?duet.frame(ts,dt):(sim.travel(dt,painter.ar),sim);
  score.steps.tick(sim);
  duet.draw(scene);refresh();
  requestAnimationFrame(draw);
}
function failure(e){
  stopped=true;loaded=false;document.body.removeAttribute('data-ready');document.body.dataset.error='true';
  $('loading').hidden=false;$('thread').hidden=true;
  $('again').hidden=false;update('phase',String(e?.message||e||'画面暂不可用。'));
  console.error(e);
}
N5Display.surface=()=>canvas;
window.addEventListener('n5profile',()=>{
 if(!loaded||lost||!painter)return;
 const next=meshKeys[N5Display.rank];
 if(!painter.pool.has(next))return;
 painter.mesh=painter.pool.get(next);painter.autoQuality=painter.quality=next;
 painter.rest=null;painter.since=null;painter.budget=1;
 if(duet.linked)duet.level=next;
 panorama.change('pixels',['fast','auto','native'][N5Display.rank]);
 painter.resize();duet.metrics(true);refresh(true);
});
async function begin(recovered=false){
  try{
    const lastQuality=meshKeys[N5Display.rank];
    panorama.update();
    painter=new Brush(canvas);
    const progress=u=>{
      $('thread').firstElementChild.style.transform='scaleX('+(.1+u*.9)+')';
      if(u>.65)update('phase','正在组装城堡…');
      else if(data.media)update('phase',u<.05?'正在载入行旅画卷…':'正在铺开山野与小径…');
    };
    await painter.ready(progress);
    if(lastQuality&&lastQuality!=='auto')await painter.setDetail(lastQuality);
    loaded=true;lost=false;stopped=false;previous=0;
    sim.travel(0,painter.ar,true);
    painter.paint(sim);
    if(painter.g.getError()!==painter.g.NO_ERROR)throw Error('图形设备无法绘制完整场景。请尝试更新浏览器。');
    refresh(true);
    await nextPaint();
    document.body.dataset.ready='true';document.body.removeAttribute('data-error');
    score.begin();
    duet.metrics(true);
    if(!recovered){
      const locked=(score.enabled||score.steps.volume>0)&&score.context?.state==='suspended'&&!score.activated;
      $('notice').dataset.audio=String(locked);
      logStatus(locked?'轻点开启声音　·　拖动环视':travelTip(),5400);
      welcome=true;
      if(new URLSearchParams(location.search).get('pair')==='1')openPanel('pair');
    }
    setTimeout(()=>{if(!lost&&loaded)$('loading').hidden=true},590);
    requestAnimationFrame(draw);
  }catch(e){failure(e)}
}
$('again').onclick=()=>window.location.reload();
canvas.addEventListener('webglcontextlost',e=>{
  e.preventDefault();lost=true;loaded=false;duet.stop();
  score.ready=false;score.steps.rest();score.park();
  document.body.removeAttribute('data-ready');$('loading').hidden=false;
  $('again').hidden=false;update('phase','图形设备连接中断，正在恢复…');
});
canvas.addEventListener('webglcontextrestored',()=>{$('again').hidden=true;begin(true);});
document.addEventListener('visibilitychange',()=>{previous=0;});
new ResizeObserver(()=>{if(loaded)painter.resize();}).observe(canvas);
window.addEventListener('online',()=>{if(loaded&&!lost)painter.polish();});
panels();route();hands();panorama.setup();duet.setup();framing.setup();begin();