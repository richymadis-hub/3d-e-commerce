/* Emevine 3D engine
 * A small, dependency-free WebGL renderer (no CDN, works offline, CSP friendly).
 * Replaces the flat SVG bottles with real 3D glass bottles, oil vials, mists and spray cans,
 * and adds the floating-products hero scene. If WebGL is unavailable, app.js falls back to the old SVG bottle.
 * Public API: window.EMV3D = { ok, html(product,size), heroInit(getProducts), heroFocus(productId) }
 */
(function(){
'use strict';
const TAU=Math.PI*2,PI=Math.PI;
const clamp=(x,a,b)=>Math.max(a,Math.min(b,x)),lerp=(a,b,t)=>a+(b-a)*t;
const RM=window.matchMedia?matchMedia('(prefers-reduced-motion: reduce)'):{matches:false};
const COARSE=window.matchMedia?matchMedia('(pointer:coarse)').matches:false;
const esc=s=>String(s).replace(/[&<>"']/g,c=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));

/* ---------------------------------------------------------------- math (column-major) */
const m4={
 I:()=>new Float32Array([1,0,0,0,0,1,0,0,0,0,1,0,0,0,0,1]),
 mul(a,b){const o=new Float32Array(16);for(let c=0;c<4;c++){const b0=b[c*4],b1=b[c*4+1],b2=b[c*4+2],b3=b[c*4+3];for(let r=0;r<4;r++)o[c*4+r]=a[r]*b0+a[4+r]*b1+a[8+r]*b2+a[12+r]*b3}return o},
 T(x,y,z){const o=m4.I();o[12]=x;o[13]=y;o[14]=z;return o},
 S(x,y=x,z=x){const o=m4.I();o[0]=x;o[5]=y;o[10]=z;return o},
 RX(a){const c=Math.cos(a),s=Math.sin(a),o=m4.I();o[5]=c;o[6]=s;o[9]=-s;o[10]=c;return o},
 RY(a){const c=Math.cos(a),s=Math.sin(a),o=m4.I();o[0]=c;o[2]=-s;o[8]=s;o[10]=c;return o},
 RZ(a){const c=Math.cos(a),s=Math.sin(a),o=m4.I();o[0]=c;o[1]=s;o[4]=-s;o[5]=c;return o},
 P(fov,asp,n,f){const t=1/Math.tan(fov/2),o=new Float32Array(16);o[0]=t/asp;o[5]=t;o[10]=(f+n)/(n-f);o[11]=-1;o[14]=2*f*n/(n-f);return o},
 L(e,t){let f=[t[0]-e[0],t[1]-e[1],t[2]-e[2]],l=Math.hypot(...f);f=f.map(v=>v/l);
  let s=[f[1]*0-f[2]*1,f[2]*0-f[0]*0,f[0]*1-f[1]*0];/* cross(f, up=(0,1,0)) */ l=Math.hypot(...s);s=s.map(v=>v/l);
  const u=[s[1]*f[2]-s[2]*f[1],s[2]*f[0]-s[0]*f[2],s[0]*f[1]-s[1]*f[0]],o=m4.I();
  o[0]=s[0];o[1]=u[0];o[2]=-f[0];o[4]=s[1];o[5]=u[1];o[6]=-f[1];o[8]=s[2];o[9]=u[2];o[10]=-f[2];
  o[12]=-(s[0]*e[0]+s[1]*e[1]+s[2]*e[2]);o[13]=-(u[0]*e[0]+u[1]*e[1]+u[2]*e[2]);o[14]=f[0]*e[0]+f[1]*e[1]+f[2]*e[2];return o}
};
const chain=(...ms)=>ms.reduce((a,b)=>m4.mul(a,b));

/* ---------------------------------------------------------------- geometry */
function gridMesh(posFn,nu,nv,wrapU,wrapV){
 const P=[];for(let j=0;j<=nv;j++)for(let i=0;i<=nu;i++)P.push(posFn(i,j));
 const id=(i,j)=>j*(nu+1)+i,V=new Float32Array((nu+1)*(nv+1)*8);
 for(let j=0;j<=nv;j++)for(let i=0;i<=nu;i++){
  const i0=wrapU?(i===0?nu-1:i-1):Math.max(i-1,0),i1=wrapU?(i===nu?1:i+1):Math.min(i+1,nu),
        j0=wrapV?(j===0?nv-1:j-1):Math.max(j-1,0),j1=wrapV?(j===nv?1:j+1):Math.min(j+1,nv);
  const a=P[id(i0,j)],b=P[id(i1,j)],c=P[id(i,j0)],d=P[id(i,j1)],
   du=[b[0]-a[0],b[1]-a[1],b[2]-a[2]],dv=[d[0]-c[0],d[1]-c[1],d[2]-c[2]];
  let n=[du[1]*dv[2]-du[2]*dv[1],du[2]*dv[0]-du[0]*dv[2],du[0]*dv[1]-du[1]*dv[0]],l=Math.hypot(...n);
  if(l<1e-12)n=[0,j===0?-1:1,0];else n=n.map(v=>v/l);
  const o=id(i,j)*8,p=P[id(i,j)];V[o]=p[0];V[o+1]=p[1];V[o+2]=p[2];V[o+3]=n[0];V[o+4]=n[1];V[o+5]=n[2];V[o+6]=i/nu;V[o+7]=j/nv}
 const I=new Uint16Array(nu*nv*6);let k=0;
 for(let j=0;j<nv;j++)for(let i=0;i<nu;i++){const a=id(i,j),b=a+1,c=a+nu+1,d=c+1;I[k++]=a;I[k++]=b;I[k++]=c;I[k++]=b;I[k++]=d;I[k++]=c}
 return{v:V,i:I,n:I.length}}
/* superellipse cross-section: n=2 is a circle, n~3.5 a soft square */
function sq(a,n){const s=Math.sin(a),c=Math.cos(a),k=2/n;return[Math.sign(s)*Math.pow(Math.abs(s),k),Math.sign(c)*Math.pow(Math.abs(c),k)]}
/* profile: control points [r,y,fillet,n] -> dense polyline with rounded corners */
function profile(pts,seg=6){const out=[],push=(r,y,n)=>out.push({r:Math.max(r,1e-5),y,n});
 for(let i=0;i<pts.length;i++){const p=pts[i],f=p[2]||0,n=p[3]||2;
  if(!f||i===0||i===pts.length-1){push(p[0],p[1],n);continue}
  const a=pts[i-1],b=pts[i+1];let d1=[p[0]-a[0],p[1]-a[1]],l1=Math.hypot(...d1);d1=[d1[0]/l1,d1[1]/l1];
  let d2=[b[0]-p[0],b[1]-p[1]],l2=Math.hypot(...d2);d2=[d2[0]/l2,d2[1]/l2];
  const q=Math.min(f,l1*.5,l2*.5),s=[p[0]-d1[0]*q,p[1]-d1[1]*q],e=[p[0]+d2[0]*q,p[1]+d2[1]*q];
  for(let k=0;k<=seg;k++){const t=k/seg,u=1-t;push(u*u*s[0]+2*u*t*p[0]+t*t*e[0],u*u*s[1]+2*u*t*p[1]+t*t*e[1],n)}}
 return out}
const lathe=(prof,nu=64)=>gridMesh((i,j)=>{const p=prof[j],q=sq(i/nu*TAU,p.n);return[p.r*q[0],p.y,p.r*q[1]]},nu,prof.length-1,true,false);
const patch=(R,n,y0,y1,uc,span,nu=26)=>gridMesh((i,j)=>{const q=sq((uc+(i/nu-.5)*span)*TAU,n);return[R*q[0],y0+(y1-y0)*j/2,R*q[1]]},nu,2,false,false);
const torus=(R,r,nu=14,nv=72)=>gridMesh((i,j)=>{const b=i/nu*TAU,a=j/nv*TAU,k=R+r*Math.cos(b);return[k*Math.cos(a),r*Math.sin(b),-k*Math.sin(a)]},nu,nv,true,true);
const sphere=(R=1)=>{const p=[];for(let k=0;k<=22;k++){const t=k/22*PI;p.push({r:Math.max(Math.sin(t)*R,1e-5),y:R-R*Math.cos(t),n:2})}return lathe(p,36)};
const quad={v:new Float32Array([-1,-1,0,0,0,1,0,0, 1,-1,0,0,0,1,1,0, 1,1,0,0,0,1,1,1, -1,1,0,0,0,1,0,1]),i:new Uint16Array([0,1,2,0,2,3]),n:6};

/* ---------------------------------------------------------------- bottle models (units: y up, bottom at y=0) */
const UNIT=1/1.5,MODELS={};
function buildModels(){
 /* Perfumes: faceted square glass flask, gold cap */
 MODELS.Perfumes={H:1.42,liq:[.075,.68],parts:[
  {r:'glass',g:lathe(profile([[0,0,0,3.6],[.34,0,.08,3.6],[.34,.82,.12,3.6],[.15,.90,.04,2.4],[.115,.95,0,2],[.115,1.06,0,2],[0,1.06,0,2]]))},
  {r:'liquid',g:lathe(profile([[0,.075,0,3.6],[.30,.075,.05,3.6],[.30,.68,.04,3.6],[0,.68,0,3.6]]))},
  {r:'collar',g:lathe(profile([[0,1.0],[.135,1.0,.012,2],[.135,1.09,.012,2],[0,1.09]]))},
  {r:'cap',g:lathe(profile([[0,1.09],[.205,1.09,.025,3.2],[.205,1.42,.06,3.2],[0,1.42]]))},
  {r:'label',g:patch(.344,3.6,.2,.62,0,.2)},{r:'label',g:patch(.344,3.6,.2,.62,.5,.2)}]};
 /* Oil perfumes: slim roller vial, navy cap */
 MODELS['Oil Perfumes']={H:1.28,liq:[.06,.55],parts:[
  {r:'glass',g:lathe(profile([[0,0,0,2.6],[.20,0,.06,2.6],[.20,.62,.09,2.6],[.09,.70,.03,2],[.08,.76,0,2],[.08,.86,0,2],[0,.86,0,2]]))},
  {r:'liquid',g:lathe(profile([[0,.06,0,2.6],[.17,.06,.05,2.6],[.17,.55,.04,2.6],[0,.55,0,2.6]]))},
  {r:'collar',g:lathe(profile([[0,.80],[.108,.80,.01,2],[.108,.90,.01,2],[0,.90]]))},
  {r:'cap',g:lathe(profile([[0,.90],[.128,.90,.02,2],[.128,1.28,.06,2],[0,1.28]]))},
  {r:'ring',g:lathe(profile([[0,.98],[.132,.98,0,2],[.132,1.02,0,2],[0,1.02]]))},
  {r:'label',g:patch(.204,2.6,.14,.52,0,.2)},{r:'label',g:patch(.204,2.6,.14,.52,.5,.2)}]};
 /* Body mists: translucent bottle with a pump */
 MODELS['Body Mists']={H:1.45,liq:[.04,.80],parts:[
  {r:'glass',g:lathe(profile([[0,0,0,2.3],[.24,0,.06,2.3],[.24,.95,.12,2.3],[.10,1.08,.05,2],[.085,1.14,0,2],[.085,1.19,0,2],[0,1.19,0,2]]))},
  {r:'liquid',g:lathe(profile([[0,.04,0,2.3],[.225,.04,.05,2.3],[.225,.80,.03,2.3],[0,.80,0,2.3]]))},
  {r:'collar',g:lathe(profile([[0,1.14],[.115,1.14,.015,2],[.115,1.26,.015,2],[0,1.26]]))},
  {r:'stem',g:lathe(profile([[0,1.26],[.03,1.26],[.03,1.37],[0,1.37]]))},
  {r:'head',g:lathe(profile([[0,1.37],[.078,1.37,.016,2],[.078,1.45,.02,2],[0,1.45]]))},
  {r:'nozzle',g:lathe(profile([[0,0],[.022,0],[.022,.08],[0,.08]])),m:chain(m4.T(.07,1.425,0),m4.RZ(-PI/2))},
  {r:'label',g:patch(.244,2.3,.2,.72,0,.26)},{r:'label',g:patch(.244,2.3,.2,.72,.5,.26)}]};
 /* Body sprays: aluminium can with black cap */
 MODELS['Body Sprays']={H:1.52,liq:[0,1],parts:[
  {r:'can',g:lathe(profile([[0,0,0,2],[.19,0,.03,2],[.19,1.0,.1,2],[.10,1.2,.04,2],[.092,1.24,0,2],[0,1.24,0,2]]),72)},
  {r:'rim',g:lathe(profile([[0,1.2],[.1,1.2,.01,2],[.1,1.27,.01,2],[0,1.27]]))},
  {r:'cap',g:lathe(profile([[0,1.27],[.13,1.27,.02,2],[.13,1.52,.07,2],[0,1.52]]))},
  {r:'label',g:patch(.194,2,.18,.88,0,.5,40)},{r:'label',g:patch(.194,2,.18,.88,.5,.5,40)}]};
}
const TYPE=cat=>MODELS[cat]?cat:'Perfumes';
const unitM=type=>chain(m4.S(UNIT),m4.T(0,-MODELS[type].H/2,0));

/* ---------------------------------------------------------------- palettes & label textures */
const hex=h=>{h=String(h||'#000066').replace('#','');if(h.length===3)h=h.split('').map(c=>c+c).join('');const n=parseInt(h,16)||0;return[(n>>16&255)/255,(n>>8&255)/255,(n&255)/255]};
const mix=(a,b,t)=>a.map((v,i)=>v*(1-t)+b[i]*t);
const GOLD=[1,.80,.38],GOLD2=[.95,.72,.30],SILVER=[.93,.95,.98],NAVY=[.02,.03,.30],CREAM=[.99,.97,.92];
const palCache=new Map();
function palette(p,type){
 const key=p.id+'|'+p.color+'|'+p.name+'|'+p.size+'|'+type;if(palCache.has(key))return palCache.get(key);
 const c=hex(p.color),liq=mix(c,[.55,.55,.62],.2);
 const label={kind:0,color:CREAM,f0:.04,gloss:.5,rough:.2,tex:key};
 const glass={kind:2,color:c,f0:.04,a2:.06};
 const base={label,glass,liquid:{kind:3,color:liq,f0:.05}};
 const pal=type==='Perfumes'?{...base,cap:{kind:1,color:GOLD,rough:.1},collar:{kind:1,color:GOLD2,rough:.06}}
  :type==='Oil Perfumes'?{...base,cap:{kind:0,color:NAVY,f0:.07,gloss:1.3,rough:.08},collar:{kind:1,color:GOLD,rough:.06},ring:{kind:1,color:GOLD2,rough:.05}}
  :type==='Body Mists'?{...base,glass:{kind:2,color:c,f0:.05,a2:.13},collar:{kind:0,color:[.96,.96,.98],f0:.06,gloss:1,rough:.2},stem:{kind:1,color:SILVER,rough:.1},head:{kind:0,color:[.97,.97,.99],f0:.06,gloss:1.1,rough:.15},nozzle:{kind:0,color:mix(c,[.1,.1,.15],.55),f0:.05,gloss:.8,rough:.2}}
  :{label,can:{kind:1,color:mix(c,[.82,.85,.9],.38),rough:.2},rim:{kind:1,color:SILVER,rough:.08},cap:{kind:0,color:[.025,.025,.04],f0:.08,gloss:1.4,rough:.08}};
 palCache.set(key,pal);return pal}
const labelAspect={Perfumes:1.26,'Oil Perfumes':.62,'Body Mists':.66,'Body Sprays':.85};
function spaced(g,txt,x,y,sp){const w=[...txt].reduce((a,c)=>a+g.measureText(c).width+sp,-sp);let cx=x-w/2;g.textAlign='left';for(const ch of txt){g.fillText(ch,cx,y);cx+=g.measureText(ch).width+sp}}
function labelCanvas(p,type){
 const asp=labelAspect[type]||1,Hd=400,Wd=Math.round(Hd*asp),cv=document.createElement('canvas');cv.width=cv.height=512;
 const g=cv.getContext('2d');g.scale(512/Wd,512/Hd);
 const bg=g.createLinearGradient(0,0,0,Hd);bg.addColorStop(0,'#FFFDF7');bg.addColorStop(1,'#EFE6D2');g.fillStyle=bg;g.fillRect(0,0,Wd,Hd);
 g.strokeStyle='#C8A14A';g.lineWidth=5;g.strokeRect(12,12,Wd-24,Hd-24);g.lineWidth=1.5;g.strokeRect(22,22,Wd-44,Hd-44);
 g.fillStyle=p.color;g.fillRect(22,Hd-58,Wd-44,36);
 const serif='"Playfair Display",Georgia,serif',sans='"Plus Jakarta Sans",system-ui,sans-serif',cx=Wd/2;
 g.fillStyle='#000066';g.textBaseline='alphabetic';
 g.font='700 '+Math.round(Hd*.058)+'px '+sans;spaced(g,'EMEVINE',cx,Hd*.17,Math.max(3,Wd*.018));
 g.strokeStyle='#C8A14A';g.lineWidth=3;g.beginPath();g.arc(cx,Hd*.34,Hd*.075,0,TAU);g.stroke();
 g.font='700 '+Math.round(Hd*.1)+'px '+serif;g.textAlign='center';g.fillStyle='#C8A14A';g.fillText('E',cx,Hd*.34+Hd*.035);
 const name=String(p.name).toUpperCase(),words=name.split(' '),lines=words.length>1&&name.length>9?[words.slice(0,Math.ceil(words.length/2)).join(' '),words.slice(Math.ceil(words.length/2)).join(' ')]:[name];
 g.fillStyle='#000066';let fs=Hd*.085;
 for(const l of lines){fs=Math.min(fs,Hd*.085);g.font='700 '+fs+'px '+serif;while(g.measureText(l).width>Wd-64&&fs>10){fs-=1;g.font='700 '+fs+'px '+serif}}
 lines.forEach((l,i)=>{g.font='700 '+fs+'px '+serif;g.textAlign='center';g.fillText(l,cx,Hd*(lines.length>1?.55+i*.115:.6))});
 g.fillStyle='#C8A14A';g.fillRect(cx-Wd*.12,Hd*.74,Wd*.24,2.5);
 g.fillStyle='#475569';g.font='600 '+Math.round(Hd*.045)+'px '+sans;g.textAlign='center';g.fillText(String(p.size||'').toUpperCase(),cx,Hd*.81);
 g.fillStyle='#fff';g.font='700 '+Math.round(Hd*.038)+'px '+sans;spaced(g,'MADE IN NIGERIA',cx,Hd-33,3);
 return cv}

/* ---------------------------------------------------------------- shaders */
const VS=`attribute vec3 aPos;attribute vec3 aNrm;attribute vec2 aUV;uniform mat4 uM;uniform mat4 uVP;
varying vec3 vW;varying vec3 vN;varying vec3 vLP;varying vec2 vUV;
void main(){vec4 w=uM*vec4(aPos,1.);vW=w.xyz;vN=(uM*vec4(aNrm,0.)).xyz;vLP=aPos;vUV=aUV;gl_Position=uVP*w;}`;
const FS=`#ifdef GL_FRAGMENT_PRECISION_HIGH
precision highp float;
#else
precision mediump float;
#endif
varying vec3 vW;varying vec3 vN;varying vec3 vLP;varying vec2 vUV;
uniform vec3 uEye;uniform vec3 uColor;uniform vec3 uFogC;uniform float uKind;uniform float uBack;uniform float uF0;uniform float uRough;uniform float uGloss;uniform float uA2;uniform float uTex;uniform float uAlpha;uniform float uFog;uniform vec2 uG;uniform sampler2D uTx;
vec3 envSoft(vec3 d){vec3 top=vec3(.66,.74,.98),mid=vec3(.26,.30,.58),bot=vec3(.05,.06,.22);return d.y>0.?mix(mid,top,smoothstep(0.,1.,d.y)):mix(mid,bot,smoothstep(0.,-1.,d.y));}
float strip(float az,float c,float w,float s){float d=abs(mod(az-c+3.14159,6.28318)-3.14159);return 1.-smoothstep(w,w+s,d);}
vec3 env(vec3 d,float r){
 vec3 c=envSoft(d);float az=atan(d.x,d.z),s=.035+r*.5;
 float band=smoothstep(-.75,-.25,d.y)*(1.-smoothstep(.62,.95,d.y));
 c+=vec3(1.,.97,.92)*strip(az,.85,.10,s)*1.8*band;
 c+=vec3(.75,.88,1.)*strip(az,-1.15,.07,s)*1.3*band;
 c+=vec3(1.,.80,.45)*strip(az,3.0,.13,s)*1.6*band;
 c+=vec3(1.,.98,.95)*smoothstep(.78-r*.3,.93,d.y)*1.7;
 return c;}
void main(){
 vec3 N=normalize(vN);if(uBack>.5)N=-N;
 vec3 V=normalize(uEye-vW);float ndv=clamp(dot(N,V),0.,1.);vec3 R=reflect(-V,N);
 float F=uF0+(1.-uF0)*pow(1.-ndv,5.);
 vec3 base=uColor;if(uTex>.5){vec4 t=texture2D(uTx,vUV);base=mix(base,t.rgb,t.a);}
 vec3 L1=normalize(vec3(-.45,.8,.55));vec3 col=vec3(0.);float a=1.;
 if(uKind<.5){
  float d=max(dot(N,L1),0.)*.75+max(dot(N,normalize(vec3(.7,.1,.4))),0.)*.25;
  col=base*(envSoft(N)*.55+d*.85)+env(R,uRough)*F*uGloss;
 }else if(uKind<1.5){
  vec3 e=mix(env(R,0.),envSoft(R)*1.1,uRough);
  col=base*e*1.12+base*(.07+envSoft(N)*.12);
 }else if(uKind<2.5){
  vec3 refl=env(R,0.)*(F*1.15+.03);
  a=clamp(F*1.1+uA2,0.,1.);col=refl+base*uA2*.9;
 }else if(uKind<3.5){
  float g=clamp((vLP.y-uG.x)/max(uG.y-uG.x,.001),0.,1.);
  float edge=pow(1.-ndv,2.);
  col=base*mix(.7,1.4,g)*(.55+.45*max(dot(N,L1),0.))+base*edge*.8+env(R,0.)*F*.4+base*.12;
 }else{
  vec2 p=vUV*2.-1.;float h=pow(max(1.-length(p),0.),uRough)*uGloss;col=uColor*h;a=h*.9;
 }
 col=mix(col,uFogC*a,uFog);
 gl_FragColor=vec4(min(col,vec3(1.6)),a)*uAlpha;
}`;
const SVS=`attribute vec4 aP;attribute float aS;uniform mat4 uVP;uniform float uT;uniform vec2 uY;uniform float uSpd;uniform float uPx;
varying float vA;varying float vPh;
void main(){vec3 p=aP.xyz;float sp=.12+fract(aP.w*7.31)*.3;float yn=mod(p.y-uY.x+uT*sp*uSpd,uY.y);p.y=uY.x+yn;p.x+=sin(uT*.55+aP.w*6.28)*.22;
 vec4 c=uVP*vec4(p,1.);gl_Position=c;gl_PointSize=max(1.,aS*uPx/c.w);
 float f=yn/uY.y;vA=(.45+.55*sin(uT*(1.4+aP.w*2.2)+aP.w*40.))*smoothstep(0.,.14,f)*smoothstep(1.,.86,f);vPh=aP.w;}`;
const SFS=`#ifdef GL_FRAGMENT_PRECISION_HIGH
precision highp float;
#else
precision mediump float;
#endif
varying float vA;varying float vPh;uniform float uWhite;uniform vec3 uTint;
void main(){vec2 d=gl_PointCoord-.5;float r=length(d)*2.;float core=pow(max(1.-r,0.),2.6);
 float cr=max(0.,1.-abs(d.x)*16.)*max(0.,1.-abs(d.y)*2.1)+max(0.,1.-abs(d.y)*16.)*max(0.,1.-abs(d.x)*2.1);
 float a=(core+cr*.85)*vA;vec3 col=mix(uTint,vec3(1.),uWhite*fract(vPh*13.));gl_FragColor=vec4(col*a,a*.92);}`;

/* ---------------------------------------------------------------- renderer */
class R3{
 constructor(cv){this.cv=cv;this.ok=false;this.init();
  cv.addEventListener('webglcontextlost',e=>{e.preventDefault();this.ok=false});
  cv.addEventListener('webglcontextrestored',()=>{this.init();if(this.onRestore)this.onRestore()})}
 init(){
  const o={alpha:true,premultipliedAlpha:true,antialias:true,depth:true,stencil:false,preserveDrawingBuffer:false,powerPreference:'high-performance'};
  const gl=this.gl=this.cv.getContext('webgl',o)||this.cv.getContext('experimental-webgl',o);
  if(!gl){this.ok=false;return}
  this.geo=new Map();this.tx=new Map();this.sb=new Map();
  const prog=(vs,fs,attrs)=>{const mk=(t,s)=>{const x=gl.createShader(t);gl.shaderSource(x,s);gl.compileShader(x);if(!gl.getShaderParameter(x,gl.COMPILE_STATUS))throw new Error(gl.getShaderInfoLog(x));return x};
   const p=gl.createProgram();gl.attachShader(p,mk(gl.VERTEX_SHADER,vs));gl.attachShader(p,mk(gl.FRAGMENT_SHADER,fs));attrs.forEach((a,i)=>gl.bindAttribLocation(p,i,a));gl.linkProgram(p);
   if(!gl.getProgramParameter(p,gl.LINK_STATUS))throw new Error(gl.getProgramInfoLog(p));
   const u={},n=gl.getProgramParameter(p,gl.ACTIVE_UNIFORMS);for(let i=0;i<n;i++){const a=gl.getActiveUniform(p,i);u[a.name]=gl.getUniformLocation(p,a.name)}return{p,u}};
  try{this.A=prog(VS,FS,['aPos','aNrm','aUV']);this.B=prog(SVS,SFS,['aP','aS'])}catch(e){console.warn('Emevine 3D shader error',e);this.ok=false;return}
  this.aniso=gl.getExtension('EXT_texture_filter_anisotropic');
  gl.enable(gl.BLEND);gl.blendFunc(gl.ONE,gl.ONE_MINUS_SRC_ALPHA);gl.enable(gl.CULL_FACE);gl.enable(gl.DEPTH_TEST);gl.clearColor(0,0,0,0);
  this.ok=true}
 ensure(W,H){const c=this.cv;if(c.width<W||c.height<H){c.width=Math.max(c.width,W);c.height=Math.max(c.height,H)}}
 buf(g){let b=this.geo.get(g);if(!b){const gl=this.gl;b={v:gl.createBuffer(),i:gl.createBuffer(),n:g.n};gl.bindBuffer(gl.ARRAY_BUFFER,b.v);gl.bufferData(gl.ARRAY_BUFFER,g.v,gl.STATIC_DRAW);gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,b.i);gl.bufferData(gl.ELEMENT_ARRAY_BUFFER,g.i,gl.STATIC_DRAW);this.geo.set(g,b)}return b}
 texture(key,mk){let t=this.tx.get(key);if(!t){const gl=this.gl;t=gl.createTexture();gl.bindTexture(gl.TEXTURE_2D,t);gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL,true);gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,gl.RGBA,gl.UNSIGNED_BYTE,mk());gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL,false);
   gl.generateMipmap(gl.TEXTURE_2D);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR_MIPMAP_LINEAR);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.LINEAR);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE);gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE);
   if(this.aniso)gl.texParameterf(gl.TEXTURE_2D,this.aniso.TEXTURE_MAX_ANISOTROPY_EXT,4);this.tx.set(key,t)}return t}
 dropTextures(){if(!this.ok)return;for(const t of this.tx.values())this.gl.deleteTexture(t);this.tx.clear()}
 begin(W,H,vp,eye,time){const gl=this.gl;this.fr={vp,eye,time,H};gl.viewport(0,0,W,H);gl.enable(gl.SCISSOR_TEST);gl.scissor(0,0,W,H);gl.depthMask(true);gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT);gl.disable(gl.SCISSOR_TEST);this.cur=null}
 use(P){const gl=this.gl;if(this.cur===P)return;this.cur=P;gl.useProgram(P.p);gl.uniformMatrix4fv(P.u.uVP,false,this.fr.vp);if(P===this.A){gl.uniform3fv(P.u.uEye,this.fr.eye)}}
 part(g,M,m,o){const gl=this.gl,u=this.A.u;this.use(this.A);const b=this.buf(g);
  gl.bindBuffer(gl.ARRAY_BUFFER,b.v);gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER,b.i);
  gl.enableVertexAttribArray(0);gl.enableVertexAttribArray(1);gl.enableVertexAttribArray(2);gl.disableVertexAttribArray(3);
  gl.vertexAttribPointer(0,3,gl.FLOAT,false,32,0);gl.vertexAttribPointer(1,3,gl.FLOAT,false,32,12);gl.vertexAttribPointer(2,2,gl.FLOAT,false,32,24);
  gl.uniformMatrix4fv(u.uM,false,M);gl.uniform3fv(u.uColor,m.color);gl.uniform1f(u.uKind,m.kind);gl.uniform1f(u.uF0,m.f0||.04);gl.uniform1f(u.uRough,m.rough||0);gl.uniform1f(u.uGloss,m.gloss==null?1:m.gloss);
  gl.uniform1f(u.uA2,o.a2==null?(m.a2||0):o.a2);gl.uniform1f(u.uBack,o.back?1:0);gl.uniform1f(u.uAlpha,o.alpha==null?1:o.alpha);gl.uniform1f(u.uFog,o.fog||0);gl.uniform3fv(u.uFogC,o.fogC||[.02,.03,.28]);gl.uniform2f(u.uG,o.g0||0,o.g1||1);
  if(m.tex&&o.mkTex){gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,this.texture(m.tex,o.mkTex));gl.uniform1i(u.uTx,0);gl.uniform1f(u.uTex,1)}else gl.uniform1f(u.uTex,0);
  gl.drawElements(gl.TRIANGLES,b.n,gl.UNSIGNED_SHORT,0)}
 bottle(type,pal,M,o={}){const gl=this.gl,md=MODELS[type],base={alpha:o.alpha,fog:o.fog,fogC:o.fogC,g0:md.liq[0],g1:md.liq[1],mkTex:o.mkTex};
  gl.depthMask(true);gl.cullFace(gl.BACK);
  for(const q of md.parts){if(q.r==='glass')continue;const m=pal[q.r];if(m)this.part(q.g,q.m?m4.mul(M,q.m):M,m,base)}
  const gm=pal.glass;gl.depthMask(false);
  gl.cullFace(gl.FRONT);for(const q of md.parts)if(q.r==='glass')this.part(q.g,M,gm,{...base,back:1,a2:(gm.a2||.06)*3.4+.16});
  gl.cullFace(gl.BACK);for(const q of md.parts)if(q.r==='glass')this.part(q.g,M,gm,base);
  gl.depthMask(true)}
 solid(g,M,m,o={}){const gl=this.gl;gl.depthMask(true);gl.cullFace(gl.BACK);this.part(g,M,m,o)}
 halo(M,color,pow,gain,alpha=1){const gl=this.gl;gl.disable(gl.DEPTH_TEST);gl.disable(gl.CULL_FACE);gl.depthMask(false);
  this.part(quad,M,{kind:4,color,rough:pow,gloss:gain},{alpha});gl.enable(gl.DEPTH_TEST);gl.enable(gl.CULL_FACE);gl.depthMask(true)}
 sparkles(key,data,y0,yr,spd,tint,white,alpha){const gl=this.gl,u=this.B.u;this.use(this.B);let b=this.sb.get(key);
  if(!b||b.data!==data){if(b)gl.deleteBuffer(b.b);b={b:gl.createBuffer(),n:data.length/5,data};gl.bindBuffer(gl.ARRAY_BUFFER,b.b);gl.bufferData(gl.ARRAY_BUFFER,data,gl.STATIC_DRAW);this.sb.set(key,b)}
  gl.bindBuffer(gl.ARRAY_BUFFER,b.b);gl.disableVertexAttribArray(2);gl.enableVertexAttribArray(0);gl.enableVertexAttribArray(1);gl.disableVertexAttribArray(2);
  gl.vertexAttribPointer(0,4,gl.FLOAT,false,20,0);gl.vertexAttribPointer(1,1,gl.FLOAT,false,20,16);
  gl.uniformMatrix4fv(u.uVP,false,this.fr.vp);gl.uniform1f(u.uT,this.fr.time);gl.uniform2f(u.uY,y0,yr);gl.uniform1f(u.uSpd,spd);gl.uniform1f(u.uPx,this.fr.H/(2*Math.tan(this.fr.fov/2)));
  gl.uniform1f(u.uWhite,white);gl.uniform3fv(u.uTint,tint);
  gl.depthMask(false);gl.disable(gl.CULL_FACE);gl.drawArrays(gl.POINTS,0,b.n);gl.enable(gl.CULL_FACE);gl.depthMask(true);this.cur=null}
}

/* ---------------------------------------------------------------- shared sprite renderer (card / modal / thumbnail bottles) */
let SR=null,OK=false;
const API={ok:false,html:()=>'',heroInit(){},heroFocus(){}};window.EMV3D=API;
try{
 buildModels();
 const sc=document.createElement('canvas');sc.width=sc.height=512;SR=new R3(sc);OK=SR.ok;
}catch(e){console.warn('Emevine 3D unavailable',e);OK=false}
if(!OK){return}
API.ok=true;

const fits=(n,seed)=>{const a=new Float32Array(n*5);let s=seed;const rnd=()=>(s=(s*16807)%2147483647)/2147483647;return{a,rnd}};
const CARD_SPARK=(()=>{const {a,rnd}=fits(9,11);for(let i=0;i<9;i++){a.set([(rnd()-.5)*3.4,rnd()*4.4-1.4,rnd()*2.2-1,rnd(),.09+rnd()*.09],i*5)}return a})();
const lift=c=>mix(c,[1,1,1],.15);

const sprites=[],pending=new Set();
let fontsReady=false;
function markAll(){sprites.forEach(s=>s.dirty=true);hero.dirty=true}
if(document.fonts){const redo=()=>{fontsReady=true;palCache.clear();SR.dropTextures();if(hero.r&&hero.r.ok)hero.r.dropTextures();markAll()};
 document.fonts.ready.then(redo);document.fonts.addEventListener&&document.fonts.addEventListener('loadingdone',redo)}

function sceneBottle(it,t,dt,W,H){
 const r=SR,still=it.mode==='still',asp=W/H,p=it.p,type=it.type,pal=palette(p,type),col=hex(p.color);
 let yaw,pitch=0,roll=0,bob=0;
 if(still){yaw=.62;pitch=.08}
 else{
  const d=it.drag;
  if(it.mode==='drag'){if(!d.on){d.vx*=.94;it.yaw+=d.vx+dt*.38}}
  else{it.hv+=((it.hover?1:0)-it.hv)*Math.min(1,dt*6);it.yaw+=dt*(.62-.4*it.hv);it.ox+=((it.mx-.5)*1.3-it.ox)*Math.min(1,dt*8);it.oy+=((it.my-.5)*.34-it.oy)*Math.min(1,dt*8)}
  yaw=it.yaw+(it.mode==='drag'?0:it.ox);pitch=Math.sin(t*.9+it.ph)*.05+(it.mode==='drag'?0:it.oy)+.06;roll=Math.sin(t*.7+it.ph)*.035;bob=Math.sin(t*1.25+it.ph)*.06}
 const fov=still?.62:.5,camZ=still?5.2:7.2,s=still?2.75:(it.mode==='spin'?2.95:it.mode==='drag'?3.3:2.6);
 const eye=[0,.12,camZ],vp=m4.mul(m4.P(fov,asp,.5,60),m4.L(eye,[0,0,0]));
 r.begin(W,H,vp,eye,t);r.fr.fov=fov;
 if(!still){
  r.halo(chain(m4.T(0,.05,-1.8),m4.S(2.7,2.7,1)),lift(col),2.1,.6);
  r.halo(chain(m4.T(0,-1.34-bob*.6,-.3),m4.S(1.05*(1-bob*.5),.2,1)),[0,0,.22],1.5,.5);
  r.sparkles('card',CARD_SPARK,-1.5,3.2,.55,[.85,.6,.2],0,.9)}
 const M=chain(m4.T(0,bob,0),m4.RY(yaw),m4.RX(pitch),m4.RZ(roll),m4.S(s),unitM(type));
 r.bottle(type,pal,M,{mkTex:()=>labelCanvas(p,type)})}

/* callout: three floating products */
function sceneTrio(it,t,dt,W,H){
 const r=SR,asp=W/H,P=window.EMV?EMV.s.products:[],pick=c=>P.find(x=>x.cat===c)||P[0];
 const set=[['Perfumes',-1.35,-.05,.9,0],['Oil Perfumes',1.4,.15,.78,1.7],['Body Sprays',.05,.05,1.05,3.1]].map(a=>({p:pick(a[0]),type:a[0],x:a[1],y:a[2],s:a[3],ph:a[4]})).filter(a=>a.p);
 const fov=.5,camZ=7.2,eye=[Math.sin(t*.3)*.25,.2,camZ],vp=m4.mul(m4.P(fov,asp,.5,60),m4.L(eye,[0,0,0]));
 r.begin(W,H,vp,eye,t);r.fr.fov=fov;
 r.halo(chain(m4.T(0,0,-2),m4.S(3.8,2.4,1)),[1,.8,.4],2.4,.38);
 r.sparkles('card',CARD_SPARK,-1.5,3.2,.55,[.85,.6,.2],0,.9);
 const ring=chain(m4.T(0,-.05,-.4),m4.RX(1.15),m4.RZ(t*.2),m4.S(1.45));r.solid(RING,ring,{kind:1,color:GOLD2,rough:.05});
 set.sort((a,b)=>a.s-b.s).forEach(a=>{const bob=Math.sin(t*1.2+a.ph)*.09;
  r.bottle(a.type,palette(a.p,a.type),chain(m4.T(a.x,a.y+bob,0),m4.RY(t*.5+a.ph),m4.RX(.06),m4.RZ(Math.sin(t*.6+a.ph)*.07),m4.S(a.s*2.1),unitM(a.type)),{mkTex:()=>labelCanvas(a.p,a.type)})})}
const RING=torus(1,.016);

function renderSprite(it,t,dt){
 const cv=it.cv;if(!cv.width||!cv.height||!SR.ok)return;
 const W=cv.width,H=cv.height;SR.ensure(W,H);
 (it.mode==='trio'?sceneTrio:sceneBottle)(it,t,dt,W,H);
 it.ctx.clearRect(0,0,W,H);it.ctx.drawImage(SR.cv,0,SR.cv.height-H,W,H,0,0,W,H)}

const io='IntersectionObserver' in window?new IntersectionObserver(es=>{es.forEach(e=>{const it=e.target._b3;if(it){it.vis=e.isIntersecting;if(it.vis)it.dirty=true}})},{rootMargin:'80px'}):null;
const ro='ResizeObserver' in window?new ResizeObserver(es=>{es.forEach(e=>{const it=e.target._b3;if(it)size(it)})}):null;
function size(it){const cv=it.cv,w=cv.clientWidth,h=cv.clientHeight;if(!w||!h)return;const d=Math.min(window.devicePixelRatio||1,2),W=Math.round(w*d),H=Math.round(h*d);
 if(cv.width!==W||cv.height!==H){cv.width=W;cv.height=H}it.w=w;it.dirty=true}
function reg(cv){
 if(cv._b3)return;const mode=cv.dataset.mode||'spin';let p=null,type='Perfumes';
 if(mode!=='trio'){p=window.EMV&&EMV.prod(cv.dataset.id);if(!p)return;type=TYPE(p.cat)}
 const it={cv,ctx:cv.getContext('2d'),p,type,mode,w:0,vis:!io||mode==='still',dirty:true,hover:false,mx:.5,my:.5,ox:0,oy:0,hv:0,yaw:.5+Math.random()*5,ph:Math.random()*9,drag:{on:false,vx:0,x:0}};
 cv._b3=it;sprites.push(it);if(ro)ro.observe(cv);else size(it);if(io&&mode!=='still')io.observe(cv);
 if(mode==='spin'&&!COARSE){const card=cv.closest('.pc');if(card){
  card.addEventListener('pointermove',e=>{const r=cv.getBoundingClientRect(),c=card.getBoundingClientRect();it.mx=clamp((e.clientX-r.left)/r.width,0,1);it.my=clamp((e.clientY-r.top)/r.height,0,1);it.hover=true;
   card.style.setProperty('--rx',(-((e.clientY-c.top)/c.height-.5)*7).toFixed(2)+'deg');card.style.setProperty('--ry',(((e.clientX-c.left)/c.width-.5)*9).toFixed(2)+'deg')});
  card.addEventListener('pointerleave',()=>{it.hover=false;it.mx=it.my=.5;card.style.setProperty('--rx','0deg');card.style.setProperty('--ry','0deg')})}}
 if(mode==='drag'){const d=it.drag;
  cv.addEventListener('pointerdown',e=>{d.on=true;d.x=e.clientX;d.vx=0;try{cv.setPointerCapture(e.pointerId)}catch(_){}});
  cv.addEventListener('pointermove',e=>{if(!d.on)return;const dx=e.clientX-d.x;d.x=e.clientX;it.yaw+=dx*.013;d.vx=dx*.013;it.dirty=true});
  const up=()=>{d.on=false};cv.addEventListener('pointerup',up);cv.addEventListener('pointercancel',up);
  cv.addEventListener('keydown',e=>{if(e.key==='ArrowLeft'){it.yaw-=.3;it.dirty=true}if(e.key==='ArrowRight'){it.yaw+=.3;it.dirty=true}});cv.tabIndex=0}}
function scan(n){if(n.nodeType!==1)return;if(n.matches&&n.matches('canvas.b3d'))reg(n);else if(n.querySelectorAll)n.querySelectorAll('canvas.b3d').forEach(reg)}
new MutationObserver(ms=>ms.forEach(m=>m.addedNodes.forEach(scan))).observe(document.documentElement,{childList:true,subtree:true});
scan(document.documentElement);

API.html=function(p,h){const nm=esc(p.name),id=esc(p.id);
 if(h<80)return `<canvas class="b3d xs" data-id="${id}" data-mode="still" role="img" aria-label="${nm}"></canvas>`;
 if(h>=200)return `<div class="b3d-wrap"><canvas class="b3d lg" data-id="${id}" data-mode="drag" role="img" aria-label="${nm}, 3D bottle. Drag to rotate."></canvas><span class="b3d-hint" aria-hidden="true">Drag to rotate</span></div>`;
 return `<canvas class="b3d ${h===120?'card3':'md'}" data-id="${id}" data-mode="spin" role="img" aria-label="${nm}"></canvas>`};

/* ---------------------------------------------------------------- hero: floating products */
const hero={dirty:true,vis:true,px:0,py:0,tx:0,ty:0};
const SL=[[.98,-.52,-2,.46,0],[1.18,.34,1.5,.40,0],[-.98,.60,-3,.36,.3],[.30,-.98,-4,.30,.3],[-.62,-.84,-6,.27,.5],[.58,.98,2,.34,0],[1.72,-.12,-5,.30,.4],[-1.32,-.18,-7,.26,.6],[1.42,.80,-3,.30,.25]];
const FOV=.52,CAMZ=40;
const wpp=(z,H)=>2*Math.tan(FOV/2)*(CAMZ-z)/H;
const SPHERE=sphere(1);
API.heroInit=function(getP){
 if(hero.on)return;const sec=document.querySelector('.hero');if(!sec)return;
 const cv=document.createElement('canvas');cv.className='hero-canvas';cv.setAttribute('aria-hidden','true');sec.insertBefore(cv,sec.firstChild);
 const r=new R3(cv);if(!r.ok){cv.remove();return}
 Object.assign(hero,{on:true,cv,r,sec,getP,stage:sec.querySelector('.hero-stage'),copy:sec.querySelector('.hero-copy'),dpr:Math.min(window.devicePixelRatio||1,COARSE?1.5:2),slow:0,t0:0});
 hero.items=[];buildHero();
 r.onRestore=()=>{hero.dirty=true};
 if(io){new IntersectionObserver(es=>{hero.vis=es[0].isIntersecting;if(hero.vis)hero.dirty=true}).observe(sec)}
 if('ResizeObserver' in window)new ResizeObserver(()=>{hero.lay=null;hero.dirty=true}).observe(sec);
 addEventListener('resize',()=>{hero.lay=null;hero.dirty=true});
 sec.addEventListener('pointermove',e=>{const b=sec.getBoundingClientRect();hero.tx=clamp((e.clientX-b.left)/b.width*2-1,-1,1);hero.ty=clamp((e.clientY-b.top)/b.height*2-1,-1,1);if(RM.matches)hero.dirty=true});
 sec.addEventListener('pointerleave',()=>{hero.tx=hero.ty=0});
 addEventListener('scroll',()=>{if(RM.matches)hero.dirty=true},{passive:true})};
function buildHero(){
 const P=hero.getP().slice(0,SL.length+1);hero.items=P.map((p,i)=>{const type=TYPE(p.cat);return{p,type,pal:palette(p,type),slot:i?i-1:-1,star:i===0,cur:null,ph:Math.random()*20,spin:.18+Math.random()*.32,dir:Math.random()<.5?-1:1}});
 if(!hero.items.length)hero.items=[];
 const pe=[];for(let i=0;i<7;i++)pe.push({x:Math.random(),y:Math.random(),z:-8+Math.random()*12,s:.012+Math.random()*.014,ph:Math.random()*9,c:i%3===0?[1,.8,.38]:i%3===1?SILVER:hex(P[i%P.length]?P[i%P.length].color:'#168A43')});hero.pearls=pe}
API.heroFocus=function(id){if(!hero.on)return;const it=hero.items.find(x=>x.p.id===id);if(!it||it.star)return;const old=hero.items.find(x=>x.star);
 if(old){old.star=false;old.slot=it.slot}it.star=true;it.slot=-1;hero.dirty=true};
function layout(){
 const sec=hero.sec,hr=sec.getBoundingClientRect(),W=hr.width,H=hr.height,narrow=W<900;let ax=W*.72,ay=H*.5,sH=300;
 if(hero.stage){const s=hero.stage.getBoundingClientRect();ax=s.left+s.width/2-hr.left;ay=s.top+s.height/2-hr.top;sH=clamp(s.height*.98,190,340)}
 const cp=hero.copy?hero.copy.getBoundingClientRect():null,limL=narrow||!cp?10:cp.right-hr.left-70,limR=W-12;
 const kr=clamp((limR-ax)/(1.72*sH),.3,1),kl=clamp((ax-limL)/(1.32*sH),.3,1);
 hero.lay={W,H,ax,ay,sH,kr,kl,narrow};
 const d=hero.dpr,cw=Math.round(W*d),ch=Math.round(H*d);if(hero.cv.width!==cw||hero.cv.height!==ch){hero.cv.width=cw;hero.cv.height=ch}
 const n=narrow?40:78,{a,rnd}=fits(n,7),hz=wpp(-6,H),hw=W/2*hz*1.15,hh=H/2*hz*1.1,u=H/700;
 for(let i=0;i<n;i++)a.set([(rnd()*2-1)*hw,(rnd()*2-1)*hh,-12+rnd()*18,rnd(),(.07+rnd()*.15)*u*(i%9===0?1.7:1)],i*5);hero.spark=a;hero.sy=[-hh,hh*2]}
function heroFrame(t,dt){
 const h=hero,r=h.r;if(!h.on||!h.vis||!r.ok)return;if(RM.matches&&!h.dirty)return;
 if(!h.lay)layout();const L=h.lay,W=L.W,H=L.H;
 // adaptive resolution
 h.slow=lerp(h.slow,dt,.05);if(!RM.matches&&h.slow>.027&&h.dpr>1){h.dpr=Math.max(1,h.dpr-.25);h.slow=0;h.lay=null;layout()}
 const ease=1-Math.exp(-dt*4);h.px+=((h.tx||(COARSE?Math.sin(t*.3)*.5:0))-h.px)*ease;h.py+=(h.ty-h.py)*ease;
 const scr=window.scrollY||0,Hp=r.cv.height;
 const eye=[h.px*3.2,-h.py*2,CAMZ],vp=m4.mul(m4.P(FOV,r.cv.width/r.cv.height,1,120),m4.L(eye,[0,0,0]));
 r.ensure(1,1);r.begin(r.cv.width,r.cv.height,vp,eye,t);r.fr.fov=FOV;r.fr.H=Hp;
 const fly=1-Math.exp(-dt*2.6),wpx=(x,y,z)=>{const k=wpp(z,H);return[(x-W/2)*k,(H/2-y)*k,z]};
 // targets
 const star=h.items.find(x=>x.star)||h.items[0];
 for(const it of h.items){let tg;
  if(it.star)tg={x:L.ax,y:L.ay-8,s:L.sH*.86,z:0,fog:0,a:1};
  else{const q=SL[it.slot]||SL[0],k=q[0]>0?L.kr:L.kl,sc=L.narrow?.82:1;tg={x:L.ax+q[0]*L.sH*k,y:clamp(L.ay+q[1]*L.sH,18,H-18),s:q[3]*L.sH*sc,z:q[2],fog:q[4],a:1}}
  if(!it.cur||RM.matches)it.cur={...tg};else for(const k in tg)it.cur[k]+=(tg[k]-it.cur[k])*fly}
 // glows
 {const c=h.items.length?hex(star.p.color):[1,.8,.4],p=wpx(L.ax,L.ay,-10),w=wpp(-10,H)*L.sH;
  r.halo(chain(m4.T(p[0],p[1],p[2]),m4.S(w*1.7,w*1.7,1)),mix(c,[1,.8,.4],.55),2.1,.5);
  for(const it of h.items){if(it.star)continue;const c2=it.cur,pp=wpx(c2.x,c2.y-scr*.06,c2.z-3),ww=wpp(c2.z-3,H)*c2.s*.75;
   r.halo(chain(m4.T(pp[0],pp[1],pp[2]),m4.S(ww,ww,1)),mix(hex(it.p.color),[.7,.8,1],.45),2.2,.5*(1-c2.fog*.6))}}
 // sparkles
 r.sparkles('hero',h.spark,h.sy[0],h.sy[1],.55*(RM.matches?0:1),[1,.82,.45],.65,1);
 // gold rings + pearls (opaque)
 {const p=wpx(star.cur.x,star.cur.y,0),k=wpp(0,H)*L.sH,sp=RM.matches?0:t;
  r.solid(RING,chain(m4.T(p[0],p[1],p[2]-.5),m4.RY(sp*.25),m4.RX(1.28),m4.RZ(sp*.12),m4.S(k*.64)),{kind:1,color:GOLD,rough:.04});
  r.solid(RING,chain(m4.T(p[0],p[1],p[2]-.5),m4.RY(-sp*.18),m4.RX(.5),m4.RZ(.7+sp*.1),m4.S(k*.82)),{kind:1,color:GOLD2,rough:.06});
  for(const q of h.pearls){let px0=L.narrow?W*(.08+.84*q.x):L.ax+(q.x*2-1)*W*.17+W*.12;if(L.narrow&&Math.abs(px0-L.ax)<L.sH*.5)px0+=(px0<L.ax?-1:1)*L.sH*.45;const pp=wpx(px0,clamp(L.ay+(q.y*2-1)*L.sH*1.05+Math.sin(sp*.8+q.ph)*10,16,H-16),q.z),rad=q.s*H*wpp(q.z,H);
   r.solid(SPHERE,chain(m4.T(pp[0],pp[1],pp[2]),m4.S(rad)),{kind:q.c===SILVER||q.c[0]>.9?1:0,color:q.c,rough:.05,f0:.08,gloss:1.2})}}
 // bottles, far to near
 const list=h.items.slice().sort((a,b)=>a.cur.z-b.cur.z);
 for(const it of list){const c=it.cur,sp=RM.matches?0:t,isS=it.star,ph=it.ph,
   yoff=(RM.matches?0:Math.sin(sp*(isS?1.1:.8)+ph)*(isS?9:15))-scr*(isS?0:.06*(1+c.z/14)),xoff=RM.matches?0:Math.cos(sp*.6+ph)*(isS?3:10);
  const p=wpx(c.x+xoff,c.y+yoff,c.z),sc=c.s*wpp(c.z,H);
  const yaw=(isS?sp*.55+.4:sp*it.spin*it.dir+ph)+h.px*(isS?.9:.5),pitch=(isS?.1:Math.sin(sp*.5+ph)*.24)+h.py*.12,roll=isS?Math.sin(sp*.6)*.04:Math.sin(sp*.35+ph)*.2;
  const M=chain(m4.T(p[0],p[1],p[2]),m4.RY(yaw),m4.RX(pitch),m4.RZ(roll),m4.S(sc),unitM(it.type));
  r.bottle(it.type,it.pal,M,{alpha:.55+.45*(1-c.fog),fog:c.fog*.65,mkTex:()=>labelCanvas(it.p,it.type)})}
 h.dirty=false}

/* ---------------------------------------------------------------- main loop + page polish */
let last=0,frame=0;
function tick(ts){requestAnimationFrame(tick);const t=ts/1000,dt=Math.min(.05,Math.max(.001,t-last));last=t;frame++;if(document.hidden)return;
 let vis=0;for(const s of sprites)if(s.vis&&s.mode!=='still')vis++;const stride=vis>18?3:2;
 for(const it of sprites){if(!it.w)continue;
  if(it.dirty){it.dirty=false;renderSprite(it,t,Math.max(dt,.016));continue}
  if(it.mode==='still'||!it.vis||RM.matches)continue;
  if(it.hover||it.drag.on||frame%stride===0)renderSprite(it,t,dt*(it.hover||it.drag.on?1:stride))}
 heroFrame(t,dt);
 if(frame%90===0){for(let i=sprites.length-1;i>=0;i--){const s=sprites[i];if(!s.cv.isConnected){io&&io.unobserve(s.cv);ro&&ro.unobserve(s.cv);sprites.splice(i,1)}}}}
requestAnimationFrame(tick);

/* callout floating-products canvas */
function callout(){const c=document.querySelector('.callout');if(!c||c.querySelector('.callout3d'))return;const cv=document.createElement('canvas');cv.className='b3d callout3d';cv.dataset.mode='trio';cv.setAttribute('aria-hidden','true');const b=c.querySelector('.btn');c.insertBefore(cv,b||null)}
/* 3D scroll reveal */
function reveal(){if(RM.matches||!io)return;const sel='.sec h2,.callout,.two>.card,.grid.three>.card,.contact-grid>.card,#trackForm,.narrow>h2';
 const els=[...document.querySelectorAll(sel)];if(!els.length)return;
 const obs=new IntersectionObserver(es=>es.forEach(e=>{if(e.isIntersecting){e.target.classList.add('in');obs.unobserve(e.target)}}),{rootMargin:'0px 0px -8% 0px',threshold:.08});
 els.forEach((el,i)=>{el.classList.add('rv');el.style.transitionDelay=(i%4)*70+'ms';obs.observe(el)});
 setTimeout(()=>els.forEach(el=>el.classList.add('in')),4500)}
function ready(){callout();reveal()}
document.readyState==='loading'?document.addEventListener('DOMContentLoaded',ready):ready();
})();
