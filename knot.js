// A trefoil centreline with a circular tube in its normal plane.
function mountKnot(stage) {
  const canvas = stage.querySelector("canvas"), ctx = canvas.getContext("2d");
  const toggle = stage.querySelector("button");
  const {sin,cos,PI,hypot} = Math, tau=2*PI;
  const normalize = v=>{const m=hypot(...v);return v.map(w=>w/m)};
  const cross = ([a,b,c],[i,j,k])=>[b*k-c*j,c*i-a*k,a*j-b*i];
  const rings=152, steps=42, mesh=[];
  for(let i=0;i<rings;i++){
    const t=tau*i/rings;
    const p=[1.31*(sin(t)+2*sin(t*2)), .9*(cos(t)-2*cos(t*2))-.21, -1.16*sin(t*3)];
    const d=normalize([1.31*(cos(t)+4*cos(2*t)), .9*(-sin(t)+4*sin(2*t)), -3.48*cos(3*t)]);
    const u=normalize(cross(d,[0,0,1])), v=cross(d,u);
    mesh.push(Array.from({length:steps},(_,j)=>{
      const a=j*tau/steps;
      const n=u.map((x,k)=>x*cos(a)+v[k]*sin(a));
      return [...p.map((x,k)=>x+.59*n[k]), ...n];
    }));
  }
  let spin=0, pitch=.31, yaw=-.24, roll=-.25, frame, last=0, visible=true, dragging=null;
  let playing=!matchMedia('(prefers-reduced-motion: reduce)').matches;
  let W,H,scale;
  function render(){
    const X=pitch+.15*sin(spin*.8),Y=yaw+.32*sin(spin),Z=roll+.125*sin(spin*.7);
    const a=cos(X),b=sin(X),c=cos(Y),d=sin(Y),e=cos(Z),f=sin(Z);
    function rot(x,y,z) {
      const w=y*a-z*b, h=y*b+z*a, q=x*c+h*d;
      return [q*e-w*f,q*f+w*e,h*c-x*d];
    }
    let L=W,T=H,R=0,B=0;
    const pts=mesh.map(row=>row.map(([x,y,z,i,j,k])=>{
      const [u,v,w]=rot(x,y,z), [nx,ny,nz]=rot(i,j,k);
      const px=u*scale+W*.5, py=v*scale+H*.5;
      L=Math.min(L,px); T=Math.min(T,py); R=Math.max(R,px); B=Math.max(B,py);
      return [px,py,w,nz, nx*-.32-ny*.67+nz*.55];
    }));
    const panels=[];
    for(let i=0;i<rings;i++){
      const one=pts[i],two=pts[(i+1)%rings];
      for(let j=0;j<steps;j++){
        const k=(j+1)%steps,P=one[j],Q=one[k],R=two[k],S=two[j];
        if(P[3]+Q[3]+R[3]+S[3]<-.12)continue;
        panels.push([P,Q,R,S,P[2]+Q[2]+R[2]+S[2],i,j]);
      }
    }
    panels.sort((p,q)=>p[4]-q[4]);
    ctx.clearRect(0,0,W,H);
    ctx.save();
    const zoom=Math.min(1.03, H*.855/(B-T), W*.89/(R-L));
    ctx.translate(W*.5,H*.5);ctx.scale(zoom,zoom);ctx.translate(-(R+L)/2,-(B+T)/2);
    ctx.lineJoin="round";
    for(const [p,q,r,s,depth,i,j] of panels){
      const light=(p[4]+q[4]+r[4]+s[4])/4, spec=Math.pow(Math.max(0,light),3);
      const rim=1-Math.min(1,Math.max(0,p[3]));
      const hue=166+54*(p[0]/W)+17*sin(i*tau/rings*2+spin*.35);
      const lum=21+10*light+depth*.75+spec*10;
      ctx.beginPath();ctx.moveTo(p[0],p[1]);ctx.lineTo(q[0],q[1]);ctx.lineTo(r[0],r[1]);ctx.lineTo(s[0],s[1]);ctx.closePath();
      ctx.strokeStyle=ctx.fillStyle='hsl('+hue+' 88% '+lum+'%)';
      ctx.lineWidth=.72;ctx.stroke();ctx.fill();
      ctx.strokeStyle='hsl('+hue+' 98% '+(55+24*spec+15*rim+depth*1.17)+'%)';
      ctx.lineWidth=1.05;
      ctx.beginPath();ctx.moveTo(p[0],p[1]);ctx.lineTo(s[0],s[1]);ctx.stroke();
      ctx.lineWidth=.69;
      ctx.beginPath();ctx.moveTo(p[0],p[1]);ctx.lineTo(q[0],q[1]);ctx.lineTo(r[0],r[1]);ctx.lineTo(s[0],s[1]);ctx.stroke();
    }
    ctx.restore();
  }
  function fit(){
    W=canvas.clientWidth;H=canvas.clientHeight;
    const dpi=Math.min(2.5,Math.max(1.45,window.devicePixelRatio));
    canvas.width=W*dpi;canvas.height=H*dpi;
    ctx.setTransform(dpi,0,0,dpi,0,0);
    scale=Math.min(W/8.5,H/6.8);render();
  }
  function loop(t){
    if(t-last>=50){spin+=Math.min(80,t-last)*.00035;last=t;render()}
    frame=requestAnimationFrame(loop);
  }
  function run(){
    cancelAnimationFrame(frame);
    if(visible&&playing&&!document.hidden) frame=requestAnimationFrame(loop);
    toggle.innerHTML=icon(playing?'pause':'play',16);
    toggle.setAttribute('aria-label',playing?'Pause rotation':'Play rotation');
    toggle.title=toggle.getAttribute('aria-label');
  }
  toggle.onclick=()=>{playing=!playing;run()};
  canvas.onpointerdown=ev=>{
    if(ev.button!==0)return;
    canvas.setPointerCapture(ev.pointerId);
    dragging=[ev.clientX,ev.clientY,yaw,pitch];playing=false;run();
  };
  canvas.onpointermove=ev=>{
    if(!dragging)return;
    yaw=dragging[2]+(ev.clientX-dragging[0])*.008;
    pitch=dragging[3]-(ev.clientY-dragging[1])*.008;render();
  };
  canvas.onlostpointercapture=()=>{dragging=null};
  canvas.onkeydown=ev=>{
    if(ev.key===' '){ev.preventDefault();toggle.click();return}
    if(!ev.key.startsWith('Arrow'))return;
    ev.preventDefault();playing=false;run();
    if(ev.key==='ArrowUp'||ev.key==='ArrowDown') pitch+=ev.key==='ArrowUp'?.13:-.13;
    else yaw+=ev.key==='ArrowLeft'?-.13:.13;
    render();
  };
  const resize=new ResizeObserver(fit), observe=new IntersectionObserver(([r])=>{visible=r.isIntersecting;run()});
  resize.observe(canvas);observe.observe(canvas);
  document.addEventListener('visibilitychange',run);run();
  return ()=>{resize.disconnect();observe.disconnect();cancelAnimationFrame(frame);document.removeEventListener('visibilitychange',run)};
}
