'use strict';
const $ = (sel,node=document)=>node.querySelector(sel);
const $$ = (sel,node=document)=>[...node.querySelectorAll(sel)];
const main=$('main');
const svgIcon={
  pause:'<path fill="currentColor" stroke="none" d="M6 4h4v16H6zM14 4h4v16h-4z"/>',
  play:'<path fill="currentColor" d="M7 4v16l12-8z"/>',
  book:'<path d="M12 6c-4-2-7-2-10-1v14c4-1 6-1 10 1 4-2 6-2 10-1V5c-4-1-6-1-10 1v14"/>',
  reset:'<path d="M3 10a9 9 0 1 1 2 8M3 4v6h6"/>',
  file:'<path d="M14 2H5v20h14V7zM14 2v6h5M9 12h6M9 16h6"/>',
  layers:'<path d="m12 2 10 5-10 5L2 7zM2 12l10 5 10-5M2 17l10 5 10-5"/>',
  code:'<path d="m6 7-5 5 5 5m12-10 5 5-5 5M14 4l-4 16"/>',
  dots:'<circle cx="6" cy="6" r="3"/><circle cx="18" cy="6" r="3"/><circle cx="6" cy="18" r="3"/><circle cx="18" cy="18" r="3"/>',
  expand:'<path d="M3 9V3h6m6 0h6v6m0 6v6h-6m-6 0H3v-6"/>',
  link:'<path d="M10 14l4-4M7.5 10.5l-3 3a4.25 4.25 0 0 0 6 6l3-3M10.5 7.5l3-3a4.25 4.25 0 0 1 6 6l-3 3"/>',
  check:'<path d="m4 12 5 5L20 6"/>',
};
function icon(name,size=18) {return `<svg width="${size}" height="${size}" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">${svgIcon[name]}</svg>`}
const catalog=[
  {id:506,name:'Determined circles',area:'Discrete geometry',color:'blue',repo:'erdos-506-circles',
   short:'How few circles can a set of points in the plane determine?',
   question:'Take n distinct points in the plane, neither all on one line nor all on one circle. What is the smallest number of distinct circles passing through at least three of them?'},
  {id:634,name:'Triangle tilings',area:'Geometry',color:'violet',repo:'erdos-634-tilings',
   short:'How many congruent triangles can fit together to form one triangle?',
   question:'For which positive integers N can a triangle be cut into exactly N congruent triangles? Both shapes may vary. Tiles can be flipped, and an edge can meet part of another edge.'},
  {id:708,name:'Interval products',area:'Number theory',color:'teal',repo:'erdos-708-research',
   short:'How many integers from an interval are needed to cover a product?',
   question:'Take n distinct integers at least 2, with maximum M. From any M consecutive integers, how many entries must we be allowed to choose so that their product is divisible by the product of the inputs?'}
];
const problem = id=>catalog.find(x=>x.id===id);
const repo=id=>'https://github.com/DenisUkranian/'+problem(id).repo;
const source=(id,path)=>repo(id)+(path.startsWith('/')?path:'/blob/main/'+path);
const papers=[
  [506,'The Minimum Number of Circles Determined by Planar Point Sets under the Elliott–Purdy–Smith Convention','publication/2026-12-02/erdos506_preprint.pdf'],
  [506,'Computational supplement for the finite cases','publication/2026-12-02/erdos506_computational_supplement.pdf'],
  [506,'Short Proofs for the Minimum Number of Determined Circles','https://arxiv.org/abs/2610.18918','Stijn Cambie, Denis Paliy and Rafał Wrona'],
  [634,'Deciding congruent triangle dissections with a quadratic list of shape pairs','paper/EP634_Angle_Classification.pdf'],
  [634,'Congruent triangle dissections via bivariate polynomials','paper/EP634_Bivariate.pdf'],
  [708,'An integral bound for Erdős Problem 708','paper/EP708_Integral_Bound.pdf'],
  [708,'A square-root deficit for the Erdős–Surányi interval product problem','paper/SquareRoot.pdf']
];
const repeat=(n,cb)=>Array.from({length:n},(_,i)=>cb(i)).join('');
const pt=(r,i,n)=>[r*Math.sin(i*2*Math.PI/n),-r*Math.cos(i*2*Math.PI/n)];
const circle=(x,y,r,attr='')=>`<circle cx="${x}" cy="${y}" r="${r}" ${attr}/>`;
function tileShape(row,i,small){
  const [x,y,a,b,c,d]=row;
  const points=[x+','+y,a+','+b,c+','+d].join(' ');
  const tone=(i*71+Math.floor(x/520)*13+Math.floor(y/280)*19)%9;
  return `<polygon points="${points}" fill="hsl(${244+tone*1.45} 79% ${47+tone*5.5}%)" ${small?'':`data-tile="${i+1}"`}/>`;
}
function dissection(small){
  return `<g transform="scale(1 -1.41421356237)" stroke-linejoin="round" stroke="${small?'#f2efff':'#faf9ff'}" stroke-width="${small?23:14}">${tiles.map((t,i)=>tileShape(t,i,small)).join('')}</g><path d="M0 0L5670 -4582.052L11340 0Z" fill="none" stroke="#5440cc" stroke-width="28"/>`;
}
function thumbnail(id) {
  let art='';
  if(id===506)art=`<g fill="none" stroke="#3064ec">
    ${repeat(4,i=>`<path d="M-110 0H110" transform="rotate(${45*i})" stroke-dasharray="3 4" opacity=".38"/>`)}
    ${circle(0,0,77,'stroke-width="1.65"')}
    ${repeat(8,i=>circle(...pt(77/(2*Math.cos(Math.PI/8)),i+.5,8),77/(2*Math.cos(Math.PI/8)),'fill="#679bff" fill-opacity=".065" stroke-width="1.2"'))}
    ${repeat(8,i=>circle(...pt(77,i,8),4.5,'fill="#2451c9" stroke="white" stroke-width="1.3"'))}
    ${circle(0,0,5,'fill="#163895" stroke="white" stroke-width="1.5"')}</g>`;
  if(id===634)art=`<g transform="translate(-145 61) scale(.025574)">${dissection(true)}</g>`;
  if(id===708)art=`<g stroke="#008d81" fill="none">
    ${[123,103,83,63,43,23].map((r,i)=>`<path d="M-${r} 27a${r} ${r*.86} 0 0 1 ${r*2} 0" stroke-width="1.65" stroke-opacity="${1-i*.08}"/>`).join('')}
    ${[-123,0].map(x=>`<path d="M${x} 27a61.5 43 0 0 1 123 0" stroke-dasharray="4 3" stroke-width="1.3"/>`).join('')}
    <path d="M-151 27H151" stroke="#154d51" stroke-width="1.3"/>
    ${repeat(29,i=>`<path d="M${(i-14)*10.25} 23v8" stroke="#307572"/>`)}
    ${[-123,-103,-83,-63,-43,-23,0,23,43,63,83,103,123].map(x=>circle(x,27,x?4.3:5.6,'fill="#008678" stroke="white" stroke-width="1.35"')).join('')}
    </g><g fill="#14524f" font-family="Georgia,serif" font-size="16" font-style="italic" text-anchor="middle"><text x="-123" y="54">c − 23</text><text x="0" y="54">c</text><text x="123" y="54">c + 23</text></g>`;
  return `<svg viewBox="-180 -106 360 212" aria-hidden="true">${art}</svg>`;
}
function home(){
  main.innerHTML=`<div class="hero"><div class="wrap mast">
    <div class="intro"><p class="eyebrow">Interactive research</p>
    <h1>Erdős Problems</h1>
    <p>Explore three problems in geometry and number theory through interactive examples, papers, and formal proofs.</p></div>
    <div class="model">
      <canvas tabindex="0" aria-label="A rotating trefoil knot. Drag or use the arrow keys to rotate. Press space to pause or resume."></canvas>
      <button type="button" class="motion" aria-label="Pause rotation">${icon('pause',16)}</button>
    </div>
  </div></div>
  <section class="wrap problems" aria-label="Problems">
    ${catalog.map(p=>`<a class="card ${p.color}" href="#${p.id}">
      <div class="art">${thumbnail(p.id)}<span class="badge">#${p.id}</span></div>
      <div class="summary"><span class="label">${p.area}</span>
      <h2>${p.name}</h2><p>${p.short}</p>
      <span class="open">${icon('play',15)} Explore problem</span></div>
    </a>`).join('')}
  </section>
  <section class="wrap paper-section" id="papers">
    <div class="section-head"><h2>Papers</h2><div class="filters" role="group" aria-label="Filter papers by problem">${[0,506,634,708].map(id=>`<button data-filter="${id}" aria-pressed="${id===0}">${id?'#'+id:'All'}</button>`).join('')}</div></div>
    ${paperList()}
  </section>
  <section class="wrap about" id="about">
    <div><h2>About this research</h2><p>Denis Paliy</p></div>
    <div><p>I study questions from the <a href="https://www.erdosproblems.com/">Erdős Problems archive</a>. These examples show how a construction works in one case. Each problem page links to the general argument and the checks behind it.</p>
    <p>My AI-assisted preprints are available for independent review. The project notes credit earlier work, identify separate formalizations, and explain which claims the computations verify.</p>
    <div class="resources">${catalog.map(p=>`<a href="${repo(p.id)}">${icon('code')} #${p.id} repository</a>`).join('')}</div></div>
  </section>`;
  const dispose=mountKnot($('.model'));
  $$('[data-filter]').forEach(b=>b.onclick=()=>{
    $$('[data-filter]').forEach(c=>c.setAttribute('aria-pressed',c===b));
    $$('[data-paper]').forEach(el=>el.hidden=b.dataset.filter!=='0'&&el.dataset.paper!==b.dataset.filter);
  });
  return dispose;
}
function paperList(one){
  return `<div class="paper-list">${papers.filter(([n])=>!one||one===n).map(([n,t,url,by])=>`
    <a class="paper ${problem(n).color}" data-paper="${n}" href="${by?url:source(n,url)}">
    <span class="badge">#${n}</span><span class="paper-info"><strong>${t}</strong><span>${by||'Denis Paliy'}</span></span>
    <span class="type">${icon('file',16)}${by?'arXiv':'PDF'}</span></a>`).join('')}</div>`;
}

const notes={
  506:{
    title:'The minimum number of circles',
    formula:'<i>f</i>(<i>n</i>) = 1 + (<i>n</i> − 1)(<i>n</i> − 2)/2 − ⌊(<i>n</i> − 1)/2⌋',
    text:`<p>The manuscript gives this minimum for <i>n</i> ≥ 9 and proves <i>f</i>(8) = 17 separately. Earlier work gives 3, 5, 8 and 11 for four through seven points, respectively.</p>
    <h3>Why the construction works</h3>
    <p>Put all but one point on a circle, pairing as many opposite points as possible. Put the last point at the center. Each pair on the rim gives a circle through the center unless the points are opposite. A circle through the center can meet the rim in at most two points, so each of these circles is distinct. Count the rim itself once.</p>
    <p>For nine points there are 28 pairs, four diameters and one outer circle. That gives 25. Showing that every admissible set gives at least this many circles is the harder direction.</p>
    <h3>Scope of the checks</h3><p>The finite cases use computational certificates. The joint paper with Stijn Cambie and Rafał Wrona gives short proofs at eight points and from fifteen onward. Rafał Wrona’s Lean proof of the Euclidean theorem is a separate formalization.</p>`,
    links:[['Proofs by case','verification/README.md'],['Reproduce the checks','REPRODUCIBILITY.md'],['Audit scope','PROOF_GAP_REGISTER.md'],['Wrona’s Lean proof','verification/lean/README.md'],['Citation','PUBLICATION_STATUS.md'],['Errata','history/README.md'],['AI disclosure','AI_USAGE_DISCLOSURE.md'],['License','LICENSE-DOCUMENTATION.md']]
  },
  634:{
    title:'Which counts admit infinitely many shapes?',
    formula:'<i>N</i> = <i>k</i>² &nbsp; or &nbsp; <i>N</i> = 2<i>k</i>² &nbsp; (<i>k</i> ≥ 1, integer)',
    text:`<p>These are exactly the counts with infinitely many tile shapes, outer triangle shapes, or pairs of shapes up to similarity. A grid divides any triangle into <i>k</i>² copies. For the second family, reflect a right triangle across a leg, then subdivide both halves.</p>
    <h3>A finite search for other counts</h3><p>The angle paper gives a decision procedure from <i>N</i> alone. When one angle label occurs at least four times at the three outer corners, the vertex count bounds the common angle denominator by 33. The resulting bound of 58,387 + 1,025(<i>N</i> + 1)² counts candidate shape pairs before a placement test that allows split edges. The second paper gives a criterion using integer arithmetic.</p>
    <p>The placement search can still be exponential. Neither preprint settles <i>N</i> = 2,875. The credits discuss Michael Beeson’s earlier observation about finite search and the role of real quantifier elimination.</p>`,
    links:[['Exact coordinates','paper/checks/tiling_280.csv'],['Pairwise check','paper/checks/verify.py'],['Strip check','paper/checks/verify_slices.py'],['Lean verification','/tree/main/lean#verification'],['Angle criterion','lean/angles/EP634/FanFinal.lean'],['Integer criterion','lean/bivariate/EP634/TwoGrid.lean'],['Earlier work and credits','PRIORITY.md'],['Citation index','STATUS.md'],['AI disclosure','AI_USAGE_DISCLOSURE.md'],['License','LICENSE-DOCUMENTATION.md']]
  },
  708:{
    title:'The square-root law',
    formula:'2<i>n</i> − <i>g</i>(<i>n</i>) = Θ(√<i>n</i>)',
    text:`<p>Write <i>g</i>(<i>n</i>) for the smallest number of entries that always suffices as an upper bound. The preprints give <span class="math">2<i>n</i> − √(6<i>n</i>) + ½ &lt; <i>g</i>(<i>n</i>) ≤ 2<i>n</i> − 1</span> for every <i>n</i> ≥ 1.</p>
    <p>The ratio <i>g</i>(<i>n</i>)/<i>n</i> tends to 2. For large <i>n</i>, the saving below 2<i>n</i> lies between two positive constant multiples of √<i>n</i>. The proof gives no explicit leading coefficient for general inputs. For products of two primes, including squares, the saving is √(6<i>n</i>) up to a bounded error.</p>
    <h3>Why seven entries are necessary here</h3>
    <p>The six inputs are 289, 323, 361, 391, 437 and 529. Their product is 17⁴ · 19⁴ · 23⁴. The interval runs from <i>c</i> − 264 to <i>c</i> + 264, where <i>c</i> = (17 · 19 · 23)² = 55,190,041.</p>
    <p>The center supplies six prime factors with multiplicity. Any other entry supplies at most one. Two factors would make their product divide the distance to the center, yet even 17² = 289 exceeds 264. Six neighbors and the center achieve the minimum for this instance, so <i>g</i>(6) ≥ 7.</p>`,
    links:[['Lean verification','/tree/main/lean#verification'],['Strict bound','lean/src/StrictResult.lean'],['Square-root law','lean/src/RootConclusion.lean'],['Semiprimes','lean/src/SPResult.lean'],['Strict bound log','lean/audit/strict-replay.txt'],['Limit log','lean/audit/limit-replay.txt'],['Second terms log','lean/audit/square-root-replay.txt'],['Earlier work and credits','PRIORITY.md'],['Build log','/actions/workflows/lean.yml']]
  }
};
function integerParam(query,key,low,high,initial){
  const value=Number(query.get(key));
  return query.has(key)&&Number.isInteger(value)&&value>=low&&value<=high ? value : initial;
}
function detail(id,query){
  const p=problem(id), result=notes[id];
  main.innerHTML=`<article class="wrap detail ${p.color}">
    <nav class="subnav" aria-label="Problems">
      <a href="#home">${icon('dots',17)} All problems</a>
      ${catalog.map(t=>`<a href="#${t.id}" class="${t.color}" ${id===t.id?'aria-current="page"':''}>#${t.id}</a>`).join('')}
    </nav>
    <div class="heading"><span class="label">Erdős problem ${id} &nbsp; · &nbsp; ${p.area}</span>
    <h1>${p.name}</h1><p>${p.question}</p>
    <div class="resources"><a href="#${id}-papers">${icon('book')} Papers</a><a href="#${id}-results">${icon('layers')} Results &amp; checks</a><a href="${repo(id)}">${icon('code')} GitHub</a></div></div>
    <section id="example" aria-label="Interactive example"></section>
    <div class="share"><button id="copy">${icon('link',17)} Copy example link</button><span role="status"></span><input readonly aria-label="Link to this example" hidden></div>
    <section id="results" class="reading"><h2>${result.title}</h2><div class="formula">${result.formula}</div>
    ${result.text}
    <h3>Sources and verification</h3>
    <div class="resources"><a href="https://www.erdosproblems.com/${id}">Original problem</a>
    ${result.links.map(([name,path])=>`<a href="${source(id,path)}">${name}</a>`).join('')}</div>
    </section>
    <section id="problem-papers" class="paper-section"><div class="section-head"><h2>Papers on #${id}</h2><a href="#papers">All papers</a></div>
    ${paperList(id)}<p class="notice">Denis Paliy’s AI-assisted preprints are available for independent review.</p></section>
  </article>`;
  const params=({506:circles,634:tilings,708:products})[id]($('#example'),query);
  const status=$('.share span'), fallback=$('.share input');
  let timeout;
  $('#copy').onclick=async()=>{
    const url=new URL(location.href);
    url.hash=id+'-example?'+new URLSearchParams(params());
    clearTimeout(timeout);fallback.hidden=true;
    try{
      await navigator.clipboard.writeText(url.href);
      status.textContent='Link copied';
      timeout=setTimeout(()=>status.textContent='',2500);
    }catch{
      status.textContent='Select and copy the link';
      fallback.hidden=false;fallback.value=url.href;fallback.select();
    }
  };
}
function circles(el,query){
  el.innerHTML=`<div class="lab">
    <div class="plot" id="circle-plot"></div>
    <div class="controls">
      <div class="cap"><h2>Count the circles</h2><button class="reset" aria-label="Reset construction" title="Reset construction">${icon('reset',20)}</button></div>
      <p>Choose two rim points to see the circle they form with the center.</p>
      <label class="range-label" for="points">Total points <output for="points" id="point-count"></output></label>
      <input id="points" type="range" min="9" max="25" value="9">
      <div class="choices"><button id="adjacent">Adjacent pair</button><button id="opposite">Opposite pair</button></div>
      <div class="pair-select"><span>Rim points</span><select aria-label="First rim point"></select>and<select aria-label="Second rim point"></select></div>
      <p class="hint" id="pair" aria-live="polite"></p>
      <div id="count" role="status"></div>
    </div></div>`;
  const slider=$('#points'),plot=$('#circle-plot');
  slider.value=integerParam(query,'n',9,25,9);
  let first=integerParam(query,'a',1,slider.value-1,1)-1,second=integerParam(query,'b',1,slider.value-1,2)-1;
  if(first===second)second=(first+1)%(slider.value-1);
  function show(focus=-1){
    const n=Number(slider.value), m=n-1, grid=m+m%2, pairs=m*(m-1)/2, diameters=Math.floor(m/2);
    const coords=i=>pt(100,i,grid),[a,b]=coords(first),[x,y]=coords(second);
    const opp=Math.abs(first-second)===grid/2;
    const factor=opp?0:10000/((a+x)**2+(b+y)**2);
    const cx=(a+x)*factor,cy=(b+y)*factor,r=Math.hypot(cx,cy);
    const left=Math.min(-127,cx-r-8),top=Math.min(-127,cy-r-8),right=Math.max(127,cx+r+8),bottom=Math.max(127,cy+r+8);
    const scale=Math.max((right-left)/345,(bottom-top)/276,1);
    plot.innerHTML=`<svg class="construction" viewBox="${left} ${top} ${right-left} ${bottom-top}" aria-label="${m} rim points and the center">
      <g fill="none" stroke="#4a71cf" stroke-width=".9" opacity=".36">
      ${repeat(m,i=>{const [p,q]=coords(i);return `<path stroke-dasharray="2 3" d="M0,0L${p},${q}"/>`})}
      ${repeat(m,i=>{if(i===m-1&&m!==grid)return '';const rad=50/Math.cos(Math.PI/grid);return circle(...pt(rad,i+.5,grid),rad)})}</g>
      ${circle(0,0,100,'fill="none" stroke="#3458c9" stroke-width="1.6"')}
      ${opp?`<path d="M${a} ${b}L${x} ${y}" stroke="#bc4d18" stroke-width="2"/>`:circle(cx,cy,r,`fill="#497eff" fill-opacity=".11" stroke="#1f54f0" stroke-width="${scale*2}"`)}
      ${circle(0,0,4.5*scale,'fill="#132862" stroke="white" stroke-width="1.2"')}
      ${repeat(m,i=>{
        const active=i===first||i===second;
        return `<g class="rim" transform="translate(${coords(i)})" role="button" tabindex="0" data-rim="${i}" aria-pressed="${active}" aria-label="Rim point ${i+1}">${circle(0,0,Math.min(12,300/grid),'fill="transparent"')}${circle(0,0,Math.min(8,(active?5.5:4.25)*scale),`fill="${active?'#ce521c':'#2559bf'}" stroke="white" stroke-width="1.4"`)}</g>`
      })}</svg>`;
    $$('.pair-select select').forEach((select,i)=>{
      select.innerHTML=repeat(m,j=>`<option value="${j}" ${j===(i?second:first)?'selected':''} ${j===(i?first:second)?'disabled':''}>${j+1}</option>`);
      select.onchange=()=>{if(i)second=+select.value;else first=+select.value;show()};
    });
    $('#point-count').textContent=n;
    $('#pair').textContent=opp?'The two points and the center lie on a diameter. This pair adds no circle.':'Points '+(first+1)+' and '+(second+1)+' with the center determine one circle.';
    $('#count').innerHTML=`<strong>${pairs-diameters+1} circles</strong><span>${pairs} pairs − ${diameters} diameters + 1 rim</span>`;
    if(focus>=0) $(`[data-rim="${focus}"]`,plot).focus({preventScroll:true});
  }
  function reset(){first=0;second=1;show()}
  function choose(e){
    const g=e.target.closest('[data-rim]');if(!g)return;
    const index=Number(g.dataset.rim);
    if(index!==second){first=second;second=index}
    show(e.type==='keydown'?index:-1);
  }
  plot.onclick=choose;
  plot.onkeydown=e=>{if(['Enter',' '].includes(e.key)){e.preventDefault();choose(e)}};
  slider.oninput=reset;
  $('#adjacent').onclick=reset;
  $('#opposite').onclick=()=>{first=0;second=Math.ceil((slider.value-1)/2);show()};
  $('.reset',el).onclick=()=>{slider.value=9;reset()};
  show();
  return ()=>({n:slider.value,a:first+1,b:second+1});
}

function classify(n){
  if(!Number.isInteger(n)||n<1||n>1000000)return 'Enter a whole number from 1 to 1,000,000.';
  const twice=!Number.isInteger(Math.sqrt(n)),k=Math.sqrt(n/(twice?2:1));
  const fmt=n=>n.toLocaleString('en-US');
  if(Number.isInteger(k))return `<strong>${fmt(n)} = ${twice?'2 × ':''}${k}².</strong> Infinitely many shapes. ${twice?'Reflect a right triangle across one leg, then subdivide both halves.':'A triangular grid works for every tile shape.'}`;
  const prefix=n===280?'A tiling exists, shown above.':n===2875?'This case remains undecided in these papers.':'The bound alone does not decide whether a tiling exists.';
  return `<strong>At most ${fmt(58387+1025*(n+1)**2)} candidate pairs of shapes.</strong> ${prefix}`;
}
function tilings(el,query){
  el.innerHTML=`<div class="lab"><div class="plot tiles">
    <svg viewBox="-360 -5150 12060 5950" aria-label="An isosceles triangle cut into 280 tiles. Select a tile here or use the slider.">${dissection(false)}
    <g font-size="354" fill="#46389e" text-anchor="middle" font-family="Georgia,serif"><text x="2430" y="-2330" transform="rotate(-39 2430 -2330)">90</text><text x="8910" y="-2330" transform="rotate(39 8910 -2330)">90</text><text x="5670" y="550">140</text></g></svg>
    </div><div class="controls">
    <div class="cap"><h2>Inspect 280 tiles</h2><button class="reset" aria-label="Reset selection" title="Reset selection">${icon('reset',20)}</button></div>
    <p>Select a tile in the dissection to inspect its exact coordinates. Every tile has sides 5, 6 and 9.</p>
    <label class="range-label" for="tile">Tile <output id="tile-no" for="tile"></output></label>
    <input type="range" id="tile" min="1" max="280" value="140">
    <div id="coords"></div>
    <p class="hint">Each pair (u, v) represents the point (u/81, v√2/81). The tile area is 10√2.</p>
    </div></div>
    <section class="checker"><div><h3>Test a tile count</h3><p>Does N belong to either infinite family?</p>
    <div class="choices"><input type="number" id="n" value="280" min="1" max="1000000" aria-label="Number of tiles"><button>25</button><button>50</button><button>280</button><button>2875</button></div>
    </div><p role="status" id="test-result"></p></section>`;
  const slider=$('#tile'), input=$('#n');
  function select(value){
    const old=$('.picked'); if(old)old.classList.remove('picked');
    $(`[data-tile="${value}"]`).classList.add('picked');
    slider.value=value;
    $('#tile-no').textContent=value+' / 280';
    const t=tiles[value-1];
    $('#coords').innerHTML=repeat(3,i=>`<span>${'ABC'[i]} &nbsp; (${t[2*i]}, ${t[2*i+1]})</span>`);
  }
  function update(){ $('#test-result').innerHTML=classify(input.valueAsNumber) }
  slider.oninput=()=>select(slider.value);
  $('.tiles').onclick=e=>{if(e.target.dataset.tile) select(e.target.dataset.tile)};
  input.oninput=update;
  $$('.checker button').forEach(b=>b.onclick=()=>{input.value=b.textContent;update()});
  $('.reset').onclick=()=>{select(140);input.value=280;update()};
  input.value=integerParam(query,'n',1,1000000,280);
  select(integerParam(query,'tile',1,280,140));update();
  return ()=>({tile:slider.value,n:input.validity.valid&&input.value?input.value:280});
}
const primes=[17,19,23];
const center=(17*19*23)**2;
function countFactors(offsets){
  return primes.map(p=>offsets.reduce((sum,v)=>{
    let x=center+v;
    while(x%p===0){sum++;x/=p}
    return sum;
  },0));
}
function products(el,query){
  el.innerHTML=`<div class="lab">
    <div class="plot product">
      <div class="meter-wrap">
      <div class="meter-title">Prime factors covered</div>
      <div id="meters"></div>
      <p id="cover-result" role="status"></p></div>
    </div>
    <div class="controls"><div class="cap"><h2>Six inputs, seven entries</h2><button class="reset" aria-label="Restore original cover" title="Restore original cover">${icon('reset',20)}</button></div>
    <p>Select offsets from <i>c</i> = 55,190,041. Try removing an entry while keeping four copies of each prime.</p>
    <div class="offsets" role="group" aria-label="Offsets from the center"></div>
    <div class="choices"><button id="clear">Clear all</button><button id="another">Another cover</button></div>
    <p class="hint">The center supplies two of each prime. Each other marked entry supplies just one prime factor.</p></div></div>`;
  let multiple=integerParam(query,'cover',1,11,1);
  function refresh(){
    const chosen=$$('.offsets [aria-pressed=true]').map(b=>Number(b.dataset.offset));
    const counts=countFactors(chosen), missing=12-counts.reduce((s,v)=>s+v,0);
    $('#meters').innerHTML=counts.map((n,i)=>`<div class="meter"><strong>${primes[i]}</strong><span class="strip">${repeat(4,j=>`<span class="${j<n?'filled':''}"></span>`)}</span><span>${n} / 4</span></div>`).join('');
    $('#cover-result').innerHTML=`<strong>${chosen.length} ${chosen.length===1?'entry':'entries'} selected</strong>`+(missing?`${missing} prime factor${missing===1?'':'s'} missing`:'All twelve factors covered');
    $('#clear').textContent=chosen.length?'Clear all':'Select all';
  }
  function preset(){
    const offsets=[-23,-19,-17,0,17,19,23].map(x=>x*multiple);
    $('.offsets').innerHTML=offsets.map(x=>`<button data-offset="${x}" title="${(center+x).toLocaleString('en-US')}" aria-pressed="true">${x===0?'0':x>0?'+'+x:'−'+(-x)}</button>`).join('');
    $$('.offsets button').forEach(b=>b.onclick=()=>{b.setAttribute('aria-pressed',b.getAttribute('aria-pressed')!=='true');refresh()});
    refresh();
  }
  $('#clear').onclick=()=>{
    const on=!$('.offsets [aria-pressed=true]');
    $$('.offsets button').forEach(b=>b.setAttribute('aria-pressed',on));refresh();
  };
  $('#another').onclick=()=>{multiple=multiple%11+1;preset()};
  $('.reset').onclick=()=>{multiple=1;preset()};
  preset();
  const mask=integerParam(query,'mask',0,127,127);
  $$('.offsets button').forEach((b,i)=>b.setAttribute('aria-pressed',!!(mask&(1<<i))));
  refresh();
  return ()=>({cover:multiple,mask:$$('.offsets button').reduce((v,b,i)=>b.getAttribute('aria-pressed')==='true'?v|(1<<i):v,0)});
}
let cleanup,active;
function route(){
  let [part,args]=location.hash.slice(1).split('?');
  if(['example','results','reset','status'].includes(part))part='708-'+(part==='results'?'results':'example');
  const [key,target]=part.split('-');
  const id=problem(Number(key))?.id;
  const nav=(!id&&['papers','about'].includes(part))?part:'home';
  $$('.bar nav a').forEach(a=>{
    if(a.id==='nav-'+nav)a.setAttribute('aria-current','page');else a.removeAttribute('aria-current');
  });
  if(active!==(id||'home')||(id&&args)){
    cleanup?.();cleanup=null;
    active=id||'home';
    if(id)detail(id,new URLSearchParams(args));else cleanup=home();
    document.title=id?'Erdős '+id+' · '+problem(id).name+' · Denis Paliy':'Erdős Problems · Denis Paliy';
  }
  const focus=id?(target==='papers'?'problem-papers':target):nav;
  const section=['problem-papers','example','results','papers','about'].includes(focus)&&document.getElementById(focus);
  if(section){section.tabIndex=-1;section.focus({preventScroll:true});section.scrollIntoView()}
  else {window.scrollTo(0,0);main.focus({preventScroll:true})}
}
$('.skip').onclick=e=>{e.preventDefault();main.focus();main.scrollIntoView()};
document.addEventListener('click',e=>{
  const link=e.target.closest('a[href^="#"]');
  if(link&&link.hash===location.hash&&link.hash!=='#main'&&!e.ctrlKey&&!e.metaKey&&!e.shiftKey){e.preventDefault();route()}
});
window.addEventListener('hashchange',route);
route();
