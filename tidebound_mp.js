'use strict';
/* =====================================================================
   TIDEBOUND MULTIPLAYER MODULE  (loaded after the game)
   One machine runs the world. Every player draws their own screen from
   the state it sends. Players explore on their own: each area (surface,
   caves, the deep, the sky, the past, a dream...) has its own enemies and
   is run separately, whoever happens to be in it.
   - Host & play:  F6 > Host and play.
   - Dedicated server: server.bat (no player at that PC). Characters saved.
   Players only ever send input. Nothing received is run as code.
   ===================================================================== */
const MP_PORT=7777,MP_MAX=8,MP_PROTO=5,MP_CHARS='tidebound-mp-chars';
const MP_SERVER=(()=>{try{return typeof nw!=='undefined'&&nw.App.argv.includes('server');}catch(e){return false;}})();
/* a server keeps its own save files, so it never touches the single-player game */
if(MP_SERVER){const P=Storage.prototype,g0=P.getItem,s0=P.setItem,r0=P.removeItem;P.getItem=function(k){return g0.call(this,'srv-'+k);};P.setItem=function(k,v){s0.call(this,'srv-'+k,v);};P.removeItem=function(k){r0.call(this,'srv-'+k);};hasSave=!!loadSave();AU.muted=true;}
const mpNode=(()=>{try{if(typeof require!=='function')return null;return {net:require('net'),os:require('os'),crypto:require('crypto'),zlib:require('zlib'),path:require('path'),cp:require('child_process')};}catch(e){return null;}})();
/* keys a player may send; n, o (photo), f1 and f2 stay on their own machine */
const MP_KEYS=[...'abcdefghijklmpqrstuvwxyz0123456789',' ','shift','tab','escape','enter','-','=','[',']','f3','arrowup','arrowdown','arrowleft','arrowright'];
const MP_PERSONAL=['salves','meals','xp','lvl','tal','way','shrine'];  /* saved with each character */
const MP_VIEW=['s7','hv','htgt','side','ctab','lastRec','track','comp','beastA','cmd','holdX','holdY'];     /* each player's own, for this session */
const mpClean=s=>String(s||'').replace(/[\x00-\x1f\x7f]/g,' ').trim().slice(0,60);
const mpName=s=>String(s||'').replace(/[^A-Za-z0-9 _-]/g,'').trim().slice(0,12)||'Sailor';
const mpValidCls=s=>Object.prototype.hasOwnProperty.call(CLASSDEF,s)?s:'ranger';
const mpTalHp=t=>t?(t.T>=1?15:0)+(t.T>=3?20:0)+(t.T>=6?30:0):0;
const mpSpd=t=>1+(t&&t.G>=1?0.06:0)+(t&&t.G>=3?0.06:0)+(t&&t.G>=6?0.08:0);
const mpNewPers=()=>({salves:2,meals:0,xp:0,lvl:1,tal:{K:0,T:0,G:0,M:0,br:{}},way:null,shrine:null});
let MPH=null,MPC=null,mpBind='0.0.0.0',mpPings=[],mpEvents=[],mpIdSeq=1,mpCtx=null,mpSavePending=false,mpXpPending=0,mpInArea=false,mpAux=false,mpHere=[],mpActing=null,mpCurKey=null;

/* ---------------- wire: [length][type][body] ; 1 json, 4 snapshot, 5 world ---------------- */
function mpPack(type,body){const h=Buffer.alloc(5);h.writeUInt32BE(body.length+1,0);h[4]=type;return Buffer.concat([h,body]);}
const mpJSON=o=>mpPack(1,Buffer.from(JSON.stringify(o),'utf8'));
function mpReader(max,onMsg,onBad){let acc=Buffer.alloc(0),dead=false;return chunk=>{if(dead)return;acc=Buffer.concat([acc,chunk]);while(acc.length>=5){const len=acc.readUInt32BE(0);if(len<1||len>max){dead=true;onBad();return;}if(acc.length<4+len)return;const type=acc[4],body=acc.slice(5,4+len);acc=acc.slice(4+len);onMsg(type,body);}};}
const mpSafe=(k,v)=>k==='__proto__'||k==='constructor'||k==='prototype'?undefined:v;
const mpParse=buf=>JSON.parse(buf.toString('utf8'),mpSafe);

/* ---------------- packing game objects (entity and map references become ids) ---------------- */
let mpPoiMap=new Map();
function mpPoiIndex(){mpPoiMap=new Map();for(const k of ['shrines','villages','hermits','camps','chests','pools','qnodes','outpostSites','dungeons'])(POI[k]||[]).forEach((o,i)=>mpPoiMap.set(o,[k,i]));(POI.villages||[]).forEach((v,i)=>(v.npcs||[]).forEach((n,j)=>mpPoiMap.set(n,['npc',i,j])));}
const mpPoiGet=r=>r[0]==='npc'?((POI.villages[r[1]]||{}).npcs||[])[r[2]]:(POI[r[0]]||[])[r[1]];
const mpId=o=>o._n||(o._n=mpIdSeq++);
function netPack(v,depth,ids){
  if(v===null||typeof v!=='object'){if(typeof v==='number')return Number.isInteger(v)?v:Math.round(v*100)/100;return typeof v==='function'?undefined:v;}
  if(v instanceof Set||v instanceof Map||depth>6)return undefined;
  if(depth>0){const r=ids.get(v);if(r!==undefined)return {$r:r};const p=mpPoiMap.get(v);if(p)return {$p:p};}
  if(Array.isArray(v))return v.map(x=>netPack(x,depth+1,ids));
  const o={},base=v.d&&v.type&&ENEMY[v.type];
  for(const k in v){if(k==='d'&&base){if(v.d!==base){const diff={};for(const j in v.d)if(v.d[j]!==base[j])diff[j]=v.d[j];o.$d=diff;}else o.$d=0;continue;}const x=netPack(v[k],depth+1,ids);if(x!==undefined)o[k]=x;}
  return o;}
function netUnpack(v,byId){if(v===null||typeof v!=='object')return v;if(Array.isArray(v))return v.map(x=>netUnpack(x,byId));if(v.$r!==undefined)return byId.get(v.$r)||null;if(v.$p)return mpPoiGet(v.$p)||null;
  const o={};for(const k in v){if(k==='$d')continue;o[k]=netUnpack(v[k],byId);}if(v.$d!==undefined){const base=ENEMY[v.type];o.d=v.$d?Object.assign({},base,v.$d):base;}return o;}

/* ---------------- the terrain (sent on joining, then only what changes) ---------------- */
const mpArrays=()=>({elev,sector,tree,wall,gate,speck,dun,door,NODEK,explored});
const MP_LIVE=['tree','wall','gate','dun','door','NODEK'];
function mpWorldPacket(){const head=Buffer.from(JSON.stringify({POI}),'utf8'),hl=Buffer.alloc(4);hl.writeUInt32BE(head.length,0);const parts0=[hl,head];for(const a of Object.values(mpArrays()))parts0.push(Buffer.from(new Uint8Array(a.buffer,a.byteOffset,a.byteLength)));
  return mpPack(5,mpNode.zlib.deflateRawSync(Buffer.concat(parts0),{level:1}));}
function mpApplyWorld(body){const raw=mpNode.zlib.inflateRawSync(body,{maxOutputLength:4e7}),hl=raw.readUInt32BE(0),head=mpParse(raw.slice(4,4+hl));let at=4+hl;
  for(const a of Object.values(mpArrays())){const view=new Uint8Array(a.buffer,a.byteOffset,a.byteLength);view.set(raw.subarray(at,at+view.length));at+=view.length;}
  for(const k in head.POI)POI[k]=head.POI[k];mpPoiIndex();
  HOLD_SITE=null;CAST_SPOTS=null;CAVE=null;SKYW=null;UPDRAFTS=null;TURT=null;RIFT_SITE=null;TIME_W=null;FORTS=null;UWP=null;chunkCache.clear();}
function mpTerrainDiff(){const A=mpArrays();if(!MPH.copy||MPH.copyS!==S){MPH.copy={};for(const n of MP_LIVE)MPH.copy[n]=A[n].slice();MPH.copyS=S;return;}
  const d=[];for(const n of MP_LIVE){const a=A[n],b=MPH.copy[n];for(let i=0;i<a.length;i++)if(a[i]!==b[i]){b[i]=a[i];if(d.length<4000)d.push([n,i,a[i]]);}}
  if(d.length){const msg=mpJSON({t:'diff',d});for(const c of mpRemote())c.sock.write(msg);}}

/* ---------------- who is aboard ---------------- */
const mpRemote=()=>MPH?MPH.clients.filter(c=>c.authed):[];
/* everyone playing: the people who joined, plus the host's own player when hosting and playing */
const mpPlayers=()=>MPH?(MPH.local?[MPH.local,...mpRemote()]:mpRemote()):[];
const mpHeroes=mpRemote;
/* the shared world is running (a server, or a host with at least one guest) */
const mpRunning=()=>!!MPH&&(MPH.dedicated||!!MPH.local);
function mpView(c){if(!c.view){c.view={};for(const k of MP_VIEW)c.view[k]=k==='s7'||k==='hv'||k==='htgt'?null:S[k];}return c.view;}
/* each player has their own companions following them */
const mpPetsGet=()=>({pet,wolf,jag,beastE});
function mpPetsSet(o){o=o||{};pet=o.pet||null;wolf=o.wolf||null;jag=o.jag||null;beastE=o.beastE||null;}
/* run code "as" a player: their body, class, level, pockets and companions */
function mpAs(c,fn){if(mpCtx===c)return fn();const view=mpView(c),sv={p:S.player,cls:S.cls,mh:S.maxHp,ms:S.maxSt,spd:CLASSDEF[c.cls].spd,pers:{},view:{}};for(const k of MP_PERSONAL)sv.pers[k]=S[k];for(const k of MP_VIEW)sv.view[k]=S[k];
  sv.pets=mpPetsGet();mpPetsSet(c.pets);
  /* mhp is health before gear bonuses, so a bonus is never added on top of itself */
  const outer=mpCtx;mpCtx=c;S.player=c.p;S.cls=c.cls;if(c.p.mhp===undefined)c.p.mhp=c.p.maxHp;S.maxHp=c.p.mhp;S.maxSt=c.p.maxSt;for(const k of MP_PERSONAL)S[k]=c.pers[k];if(S.shrine===null||S.shrine===undefined)S.shrine=sv.pers.shrine;for(const k of MP_VIEW)S[k]=view[k];CLASSDEF[c.cls].spd=BASE_SPD[c.cls]*mpSpd(c.pers.tal);if(!S.comp&&S.comps&&S.comps.length)S.comp=S.comps[0];
  try{return fn();}finally{c.p.mhp=S.maxHp;c.pets=mpPetsGet();mpPetsSet(sv.pets);for(const k of MP_PERSONAL){c.pers[k]=S[k];S[k]=sv.pers[k];}for(const k of MP_VIEW){view[k]=S[k];S[k]=sv.view[k];}
    CLASSDEF[c.cls].spd=sv.spd;S.player=sv.p;S.cls=sv.cls;S.maxHp=sv.mh;S.maxSt=sv.ms;mpCtx=outer;}}
/* ...and with their keyboard, mouse, screen, menu and map */
function mpWithHero(c,fn){const sv={w:W,h:H,ox:OX,oy:OY,k:Object.assign({},keys),pr:Object.assign({},pressed),m:Object.assign({},mouse),modal,map:mapOpen,arrow:S.arrow,inf:S.inf},wipe=(o,src)=>{for(const x in o)delete o[x];Object.assign(o,src);};
  const inMenu=!!c.modal||c.map;
  try{S.arrow=c.arrow;S.inf=c.inf;wipe(keys,c.keys);wipe(pressed,c.pressed);W=c.w;H=c.h;modal=c.modal;mapOpen=c.map;OX=Math.round(c.cam.x*VS-BW/2);OY=Math.round(c.cam.y*VS-BH/2);
    Object.assign(mouse,inMenu?{x:c.mouse.sx,y:c.mouse.sy}:{x:(c.mouse.wx*VS-OX)*PS,y:(c.mouse.wy*VS-OY)*PS},{l:c.mouse.l,r:c.mouse.r,lp:c.mouse.lp});mpAs(c,fn);}
  finally{c.modal=modal;c.map=mapOpen;c.arrow=S.arrow;c.inf=S.inf;S.arrow=sv.arrow;S.inf=sv.inf;wipe(keys,sv.k);wipe(pressed,sv.pr);Object.assign(mouse,sv.m);W=sv.w;H=sv.h;OX=sv.ox;OY=sv.oy;modal=sv.modal;mapOpen=sv.map;}}
/* nothing pressed, no menu, camera left alone: for running the world itself */
function mpQuiet(fn){const k=Object.assign({},keys),pr=Object.assign({},pressed),m=Object.assign({},mouse),sv={modal,map:mapOpen,x:cam.x,y:cam.y,help:showHelp},wipe=(o,src)=>{for(const x in o)delete o[x];Object.assign(o,src);};
  wipe(keys,{});wipe(pressed,{});mouse.l=mouse.r=mouse.lp=false;modal=null;mapOpen=false;
  try{fn();}finally{const raised=modal;wipe(keys,k);wipe(pressed,pr);Object.assign(mouse,m);modal=sv.modal;mapOpen=sv.map;cam.x=sv.x;cam.y=sv.y;showHelp=sv.help;return raised;}}

/* ---------------- areas: each keeps its own enemies and effects ---------------- */
const mpBagGet=()=>({enemies,projs,loot,traps,delayed,boulders,tele,waves,volleys,hrings,sfx,fsfx,wlfx,cballs,spores,tcloud,ctraps,cpatches,cbait,sproj,beastArea,spawnTick,expTick,parts,nums,toasts,banner,chunkState,surfStore,skyStore,layerStore,pastStore,bosses,dunAct,huntEnt,floodZone,locho,EV,legendE,nemE,siege,holdGuards,chimes,chimeT,gust,castR,convoy,RIFT,arenaC,arenaRun,dreamC,dreamRun,shellC,shellShake,UW,SKY,LAYER,PAST,mpEvents});
function mpBagSet(b){({enemies,projs,loot,traps,delayed,boulders,tele,waves,volleys,hrings,sfx,fsfx,wlfx,cballs,spores,tcloud,ctraps,cpatches,cbait,sproj,beastArea,spawnTick,expTick,parts,nums,toasts,banner,chunkState,surfStore,skyStore,layerStore,pastStore,bosses,dunAct,huntEnt,floodZone,locho,EV,legendE,nemE,siege,holdGuards,chimes,chimeT,gust,castR,convoy,RIFT,arenaC,arenaRun,dreamC,dreamRun,shellC,shellShake,UW,SKY,LAYER,PAST,mpEvents}=b);}
/* the area a player has just stepped into: keep what the game set up for it, and nothing left over from the old one */
function mpFreshBag(before){const b=mpBagGet(),old=k=>b[k]===before[k];
  for(const k of ['enemies','projs','loot','traps','delayed','boulders','tele','waves','volleys','hrings','sfx','fsfx','wlfx','cballs','spores','tcloud','ctraps','cpatches','cbait','sproj','holdGuards','parts','nums','mpEvents'])if(old(k))b[k]=[];
  if(old('banner'))b.banner=null;if(old('bosses'))b.bosses={};if(old('chimes'))b.chimes=[0,0,0,0];if(old('chunkState'))b.chunkState=new Map();b.spawnTick=0;
  for(const k of ['gust','siege','castR','convoy','EV','locho','legendE','nemE','huntEnt','dunAct','floodZone'])if(old(k))b[k]=null;return b;}
const mpKeyNow=c=>LAYER?(LAYER===ARENA_L||LAYER===DREAM_L?LAYER.id+':'+c.id:LAYER.id):SKY?'sky':PAST?'past':UW?(RIFT?'rift:'+c.id:'uw'):'ground';
const mpAreaName=k=>({ground:'ON THE SURFACE',cave:'IN THE HOLLOW BELOW',uw:'UNDERWATER',sky:'IN THE SKY ISLES',past:'1,000 YEARS AGO',shell:'ON THE TITAN'})[k]||(k.startsWith('dream')?'DREAMING':k.startsWith('arena')?'IN THE ARENA':'IN THE ABYSS RIFT');
const mpLoad=k=>mpBagSet(MPH.areas.get(k)),mpStore=k=>MPH.areas.set(k,mpBagGet());
/* did that move the player to another area? if so, leave this one as it was and move them */
function mpDetect(c,key,before,x,y){const now=mpKeyNow(c);if(now===key)return false;const fresh=mpFreshBag(before);mpBagSet(before);
  if(key==='ground')c.ret={x,y};
  if(now==='ground'&&c.ret&&!c.travelled&&/^(cave|sky|dream|arena)/.test(key)){c.p.x=c.ret.x;c.p.y=c.ret.y;}
  const area=MPH.areas.get(now);if(!area||/^(dream|arena|rift)/.test(now))MPH.areas.set(now,fresh);else if(c.local&&fresh.banner)area.banner=fresh.banner;
  c.key=now;c.pets={};c.p.inv=Math.max(c.p.inv,1.5);c.cam={x:c.p.x,y:c.p.y};c.hv=null;return true;}

/* ---------------- a player's character in the world ---------------- */
function mpHero(c){if(c.p&&c.game===S)return c.p;const ch=c.saved;c.game=S;if(c.local){c.p=S.player;return c.p;}
  const sh=POI.shrines[S.shrine]||POI.shrines[0],ok=ch&&canStand(ch.x,ch.y,11,0),p=makePlayer(ok?ch.x:sh.x+rr(-30,30),ok?ch.y:sh.y+40);
  c.bonus=ch&&ch.bonus||0;p.maxHp=Math.max(60,CLASSDEF[c.cls].hp+mpTalHp(c.pers.tal)+c.bonus);p.mhp=p.maxHp;p.hp=ch?Math.min(p.maxHp,Math.max(1,ch.hp)):p.maxHp;p.maxSt=Math.max(100+(c.pers.tal&&c.pers.tal.G>=2?20:0),ch&&ch.st||0);p.st=p.maxSt;c.pets={};p.inv=2;
  if(c.pers.shrine===null)c.pers.shrine=S.shrine;c.p=p;c.cam={x:p.x,y:p.y};c.down=false;c.key='ground';c.ret=null;return p;}
function mpOpenMenus(){if(pressed.i)modal={kind:'codex',sel:0};else if(pressed['9']){nemEnsure();modal={kind:'war'};}else if(pressed['0'])modal={kind:'stable'};else if(pressed['='])modal={kind:'captain'};
  else if(pressed['-'])modal={kind:'stars'};else if(pressed.f3)modal={kind:'advjournal',page:0};else if(pressed.l&&S.lore){const arcs=ARCS.filter(arcSeen),i=arcs.findIndex(a=>a.id===S.lore.track);modal={kind:'journal',arc:Math.max(0,i),sel:0};}
  else if(pressed['[']){if(forgeNearOk())modal={kind:'forge',el:null};else toast('Forge spells at a shrine or at your Tidehold','#ffe28a');}else if(pressed.m){mapOpen=true;}}
/* one player's turn, in whatever area is loaded: their menu, their map, or their hero with every control */
function mpPlayerStep(c,dt,lead){const p=c.p,host=S;c.play+=dt;
  if(c.down){c.downT-=dt;const helped=mpHere.some(o=>o!==c&&!o.down&&o.key===c.key&&dist(o.p.x,o.p.y,p.x,p.y)<50);c.revT=helped?c.revT+dt:Math.max(0,c.revT-dt);
    if(c.revT>=2){c.down=false;p.hp=Math.round(p.maxHp*0.5);p.inv=2;mpTell(c.name+' is back on their feet','#9fe0ff');}
    else if(c.downT<=0){const sh=POI.shrines[c.pers.shrine]||POI.shrines[S.shrine]||POI.shrines[0];c.down=false;p.hp=Math.round(p.maxHp*0.5);p.inv=2;p.x=sh.x;p.y=sh.y+40;p.mount=null;c.key='ground';c.ret=null;c.cam={x:p.x,y:p.y};c.modal=null;mpTell(c.name+' wakes at their shrine','#9fe0ff');}
    c.pressed={};c.mouse.lp=false;return;}
  const key=c.key,before=mpBagGet(),x=p.x,y=p.y,heard=mpEvents,said=heard.length;c.travelled=false;mpActing=c;
  try{mpWithHero(c,()=>{for(const k in pressed)if(k.indexOf('arrow')===0&&!c.local)hackKey(k);
      /* the leader got these while the world ran; everyone else gets them on their own turn */
      if(c!==lead){crSelf(dt);wlSelf(dt);talTick(dt);drelicTick(dt);updCompanions(dt);beastTick(dt);}
      if(modal){if(mouse.lp)drawModal();updModal();}
      else if(mapOpen){if(pressed.m||pressed.escape)mapOpen=false;}
      else{updPlayer(dt);if(MODE==='play'&&!modal){crKeys(dt);shipRam();if(!modal)mpOpenMenus();}}});}
  catch(e){console.error(e);c.modal=null;c.map=false;}
  finally{mpActing=null;}
  c.pressed={};c.mouse.lp=false;if(S!==host||MODE!=='play')return;
  if(c.modal||c.map)p.inv=Math.max(p.inv,0.3);p.ult=Math.min(100,p.ult+dt*1.5);
  /* if that step took them somewhere else, its sights and sounds go with them */
  if(mpDetect(c,key,before,x,y))c.ev.push(...heard.splice(said));else{const k=c.travelled?1:Math.min(1,dt*8);c.cam.x+=(p.x-c.cam.x)*k;c.cam.y+=(p.y-c.cam.y)*k;}}
/* things the game only does for "the player", done for the others in this area too */
function mpOthers(list,lead,dt){for(const c of list){if(c===lead||c.down)continue;const p=c.p;
    for(const b of projs){if(b.own!=='e'||b.life<=0||dist(b.x,b.y,p.x,p.y)>=b.r+p.r)continue;mpAs(c,()=>hurtPlayer(b.dmg,b.x-b.vx*0.05,b.y-b.vy*0.05,{slow:b.slow,poison:b.poison}));b.life=0;}
    for(const b of cballs){if(b.own!=='e'||b.life<=0||dist(b.x,b.y,p.x,p.y)>=b.r+p.r)continue;mpAs(c,()=>hurtPlayer(b.dmg,b.x,b.y,{}));b.life=0;}
    /* a shard picked up here can open a choice: it belongs to the one who picked it up */
    const near=loot.filter(l=>dist(l.x,l.y,p.x,p.y)<95);if(near.length){const all=loot,m0=modal;loot=near;modal=c.modal;mpAs(c,()=>updLoot(dt));c.modal=modal;modal=m0;loot=all.filter(l=>!l.got);}
    if(UW&&!RIFT){const vent=genUW().vents.some(v=>dist(p.x,p.y,v.x,v.y)<46);p.air=vent?Math.min(100,(p.air||0)+45*dt):Math.max(0,(p.air===undefined?100:p.air)-8*dt*(S.tools.divebell?0.5:1));if(p.air<=0)mpAs(c,()=>{p.hp-=10*dt;if(p.hp<=0){p.hp=0;die();}});}}}
/* run one area's world: the leader is only the one the game's code looks at */
function mpAreaStep(key,list,dt,primary){const lead=list.find(c=>!c.down)||list[0];MP_ANCHORS=list.map(c=>c.p);mpAux=!primary;
  MP_EACH=fn=>{for(const c of list)if(!c.down&&c.key===key)mpAs(c,()=>fn(c.p));};
  const clock=primary?null:{time:S.time,stageClock:S.stageClock,stage:S.stage,seaBase:S.seaBase,threat:S.threat,threatNext:S.threatNext,tideHold:S.tideHold,tideBlend:S.tideBlend,weather:Object.assign({},S.weather),buff:Object.assign({},S.buff),torchT:S.torchT,oilT:S.oilT,bountyT:S.bountyT};
  const before=mpBagGet(),x=lead.p.x,y=lead.p.y;lead.travelled=false;let raised=null;hitStopT=0;slowmoT=0;
  mpAs(lead,()=>{mpInArea=true;try{raised=mpQuiet(()=>_mpUpdate(dt));}finally{mpInArea=false;}});
  if(clock)Object.assign(S,clock);mpAux=false;
  if(raised&&!lead.modal)lead.modal=raised;
  mpOthers(list,lead,dt);const said=mpEvents;if(mpDetect(lead,key,before,x,y))for(let i=said.length-1;i>=0;i--)if(said[i][0]==='B'||said[i][0]==='t')lead.ev.unshift(...said.splice(i,1));return lead;}
/* news for everyone, whatever area they are in */
function mpTell(t,col){if(!MPH){toast(t,col);return;}MPH.notes.push(['t',t,col]);if(MPH.local)MPH.mine.push([t,col]);}
/* pausing and resuming work for everyone, even while the world is standing still */
function mpSharedKeys(){for(const c of mpPlayers()){const p=c.pressed;if(p.p||(p.escape&&!c.modal&&!c.map)){paused=!paused;mpTell(c.name+(paused?' paused the game':' resumed the game'),'#cde');delete p.p;delete p.escape;}
    if(paused){c.pressed={};c.mouse.lp=false;}}}
function mpWorldStart(){const first=mpPlayers()[0];selClass=first.cls;startGame(!!loadSave());paused=false;showHelp=0;modal=null;MPH.areas=new Map([['ground',mpBagGet()]]);}
/* the story ended (or returned to the title): let anyone click through it */
function mpOffStage(dt){if(MODE==='title'){if(MPH.dedicated)mpWorldStart();return;}const go=mpPlayers().some(c=>c.mouse.lp||c.pressed.enter||c.pressed[' ']);
  mpQuiet(()=>{if(go){pressed.enter=true;mouse.lp=true;}_mpUpdate(dt);});for(const c of mpPlayers()){c.pressed={};c.mouse.lp=false;}}
function mpWorldStep(dt){const H0=MPH;if(!H0||!mpPlayers().length)return;
  if(H0.dedicated&&(MODE==='title'||!S||!H0.areas))mpWorldStart();
  mpSharedKeys();if(paused)return;if(MODE!=='play'){mpOffStage(dt);return;}
  const world=S,groups=new Map();for(const c of mpPlayers()){mpHero(c);if(!H0.areas.has(c.key))c.key='ground';if(!groups.has(c.key))groups.set(c.key,[]);groups.get(c.key).push(c);}
  H0.pings=H0.pings.filter(q=>(q.t-=dt)>0);
  /* the surface goes first: the world's clocks (tide, seasons, war, sieges) run there */
  const order=[...groups.keys()].sort((a,b)=>(b==='ground')-(a==='ground'));let primary=true;
  for(const key of order){const list=groups.get(key);mpLoad(key);mpHere=list;mpCurKey=key;try{const lead=mpAreaStep(key,list,dt,primary);primary=false;for(const c of list)if(c.key===key&&S===world)mpPlayerStep(c,dt,lead);mpStore(key);}finally{mpHere=[];MP_ANCHORS=null;MP_EACH=null;mpCurKey=null;}if(S!==world)return;}
  for(const k of [...H0.areas.keys()])if(k!=='ground'&&!mpPlayers().some(c=>c.key===k))H0.areas.delete(k);
  if(mpXpPending){const n=mpXpPending;mpXpPending=0;for(const c of mpPlayers()){const o=c.pers;o.xp=(o.xp||0)+n;o.lvl=o.lvl||1;while(o.xp>=xpNeed(o.lvl)){o.xp-=xpNeed(o.lvl);o.lvl++;mpTell(c.name+' reached level '+o.lvl,'#c8d8ff');}}}}

/* ---------------- host and play: switch between playing alone and sharing ---------------- */
function mpEnterShared(){const H0=MPH;if(H0.dedicated||H0.local||MODE!=='play'||!S)return;if(photo)photo=null;if(RIFT)riftEnd(false);if(LAYER)layerExit(true);if(SKY)skyExit(true);if(UW)uwSurface(true);if(PAST)pastExit(true);
  const pers={};for(const k of MP_PERSONAL)pers[k]=S[k];if(!pers.tal)pers.tal=mpNewPers().tal;S.player.mhp=S.maxHp;
  H0.local={id:0,local:true,authed:true,name:H0.name,cls:S.cls,p:S.player,game:S,pers,view:null,keys:{},pressed:{},mouse:{wx:0,wy:0,sx:0,sy:0,l:false,r:false,lp:false},w:W,h:H,modal,map:mapOpen,cam:{x:cam.x,y:cam.y},arrow:S.arrow,inf:S.inf,key:'ground',ret:null,down:false,deaths:0,play:0,says:[],ev:[],pets:mpPetsGet()};
  H0.areas=new Map([['ground',mpBagGet()]]);}
/* make a player's character the game's own again (the host's, for drawing and saving) */
function mpPublish(c){const view=mpView(c);S.player=c.p;S.cls=c.cls;S.maxHp=c.p.mhp||c.p.maxHp;S.maxSt=c.p.maxSt;mpPetsSet(c.pets);for(const k of MP_PERSONAL)S[k]=c.pers[k];for(const k of MP_VIEW)S[k]=view[k]===null?undefined:view[k];
  S.arrow=c.arrow;S.inf=c.inf;CLASSDEF[c.cls].spd=BASE_SPD[c.cls]*mpSpd(c.pers.tal);modal=c.modal;mapOpen=c.map;cam.x=c.cam.x;cam.y=c.cam.y;}
function mpExitShared(){const H0=MPH,c=H0.local;if(!c)return;H0.local=null;if(c.key!=='ground'&&H0.areas.has(c.key)){mpLoad(c.key);const g0=H0.areas.get('ground'),r=c.ret||{x:c.p.x,y:c.p.y};
    for(const st of [layerStore,skyStore])if(st){st.enemies=g0.enemies;st.x=r.x;st.y=r.y;}if(surfStore)surfStore.enemies=g0.enemies;if(pastStore){pastStore.enemies=g0.enemies;pastStore.chunkState=g0.chunkState;}}
  else if(H0.areas.has('ground'))mpLoad('ground');mpPublish(c);H0.areas=null;MP_ANCHORS=null;}
/* the host's own keyboard and mouse, as one more player's input */
function mpReadLocal(){const c=MPH.local,k={},pr={};for(const x in keys)if(keys[x])k[x]=true;for(const x in pressed)if(pressed[x]&&!['n','o','f1','f2','f4'].includes(x))pr[x]=true;
  if(pressed.n)toggleMute();if(pressed.f1)showHelp=showHelp>0?0:60;if(pressed.f2)togglePack();const w=mouseWorld();
  Object.assign(c,{keys:k,pressed:pr,w:W,h:H,modal,map:mapOpen,cls:S.cls,p:S.player});Object.assign(c.mouse,{wx:w.x,wy:w.y,sx:mouse.x,sy:mouse.y,l:mouse.l,r:mouse.r});if(mouse.lp)c.mouse.lp=true;
  for(const x of MP_PERSONAL)c.pers[x]=S[x];c.arrow=S.arrow;c.inf=S.inf;}

/* ---------------- saved characters ---------------- */
function mpChars(){try{return JSON.parse(localStorage.getItem(MP_CHARS)||'{}',mpSafe)||{};}catch(e){return {};}}
function mpStoreChar(c){if(!c.authed||c.local||!c.p||!S||c.game!==S)return;const all=mpChars(),at=c.key==='ground'?c.p:c.ret||c.p;
  all['@'+c.name.toLowerCase()]={name:c.name,hash:c.hash,cls:c.cls,x:Math.round(at.x),y:Math.round(at.y),hp:Math.max(1,Math.round(c.p.hp)),bonus:Math.max(0,(c.p.mhp||c.p.maxHp)-CLASSDEF[c.cls].hp-mpTalHp(c.pers.tal)),st:c.p.maxSt,pers:c.pers,deaths:c.deaths,play:Math.round(c.play),arrow:c.arrow,inf:c.inf};
  localStorage.setItem(MP_CHARS,JSON.stringify(all));}
function mpSaveAll(){if(!MPH)return;for(const c of mpRemote())mpStoreChar(c);if(MPH.dedicated&&S&&MODE==='play'&&!mpCtx){save();MPH.savedAt=Date.now();}}

/* ---------------- hosting ---------------- */
function mpHostStart(name,dedicated){if(!mpNode){mpStatus('Multiplayer needs the NW.js version of the game');return;}if(MPH||MPC)return;
  let code='';if(dedicated){try{code=localStorage.getItem('tidebound-mp-code')||'';}catch(e){}}if(!/^\d{6}$/.test(code)){code=String(mpNode.crypto.randomInt(0,1000000)).padStart(6,'0');if(dedicated)localStorage.setItem('tidebound-mp-code',code);}
  const H0={code,name:dedicated?'':mpName(name),dedicated:!!dedicated,clients:[],local:null,areas:null,fails:{},nextId:1,chat:[],pings:[],notes:[],mine:[],acc:0,sAcc:0,tAcc:0,full:0,ms:0,bytes:0,kbs:0,savedAt:0};MPH=H0;mpEvents=[];if(!dedicated)mpRemember({name:H0.name});
  H0.server=mpNode.net.createServer(mpAccept);H0.server.on('error',e=>{mpHostStop();mpStatus(e.code==='EADDRINUSE'?'Something is already hosting on this PC':'Could not host: '+(e.code||'error'));});
  H0.server.listen(MP_PORT,mpBind,()=>mpStatus(dedicated?'Server running':'Hosting. Friends join with your address and this code'));}
function mpHostStop(){const H0=MPH;if(!H0)return;mpSaveAll();if(H0.local)mpExitShared();MPH=null;for(const c of H0.clients){try{c.sock.end(mpJSON({t:'no',why:'The host closed the game'}));}catch(e){}}try{H0.server.close();}catch(e){}mpStatus('Stopped hosting');}
function mpAccept(sock){const H0=MPH;if(!H0){sock.destroy();return;}const addr=sock.remoteAddress||'?';if((H0.fails[addr]||0)>=5||H0.clients.length>=MP_MAX+3){sock.destroy();return;}
  sock.setNoDelay(true);const c={sock,authed:false};H0.clients.push(c);const drop=()=>mpDrop(c);const timer=setTimeout(()=>{if(!c.authed)drop();},5000);
  sock.on('data',mpReader(4096,(type,body)=>{let m;try{if(type!==1)throw 0;m=mpParse(body);if(!m||typeof m!=='object')throw 0;}catch(e){drop();return;}
    if(c.authed){if(m.t==='in')mpInput(c,m);else if(m.t==='say')mpGuestSay(c,m.text);else if(m.t==='ping')mpGuestPing(c,m);else if(m.t==='rtt'&&Number.isFinite(m.ts))sock.write(mpJSON({t:'rtt',ts:m.ts}));return;}
    const no=why=>{try{sock.end(mpJSON({t:'no',why}));}catch(e){}};
    if(m.t!=='hello'||m.v!==MP_PROTO){no('Different game version');return;}
    if(String(m.code)!==H0.code){H0.fails[addr]=(H0.fails[addr]||0)+1;no('Wrong join code');return;}
    if(mpRemote().length>=MP_MAX){no('The crew is full');return;}
    const name=mpName(m.name),key='@'+name.toLowerCase(),hash=mpNode.crypto.createHash('sha256').update(String(m.token||'').slice(0,64)).digest('hex'),ch=mpChars()[key];
    if((ch&&ch.hash!==hash)||(!H0.dedicated&&name.toLowerCase()===H0.name.toLowerCase())){no('That name belongs to another player');return;}
    if(mpRemote().some(o=>o.name.toLowerCase()===name.toLowerCase())){no('That name is already playing');return;}
    c.authed=true;clearTimeout(timer);Object.assign(c,{id:H0.nextId++,name,hash,saved:ch||null,cls:mpValidCls(m.cls),keys:{},pressed:{},mouse:{wx:0,wy:0,sx:0,sy:0,l:false,r:false,lp:false},w:1280,h:720,p:null,game:null,world:null,key:'ground',ret:null,down:false,modal:null,map:false,view:null,says:[],ev:[],pingT:0,
      pers:Object.assign(mpNewPers(),ch&&ch.pers),deaths:ch&&ch.deaths||0,play:ch&&ch.play||0,arrow:ch&&ch.arrow||0,inf:ch&&ch.inf||0});
    mpScreen(c,m);sock.write(mpJSON({t:'welcome',id:c.id,back:!!ch}));mpTell(c.name+(ch?' returns (':' joins (')+CLASSDEF[c.cls].name+')','#9fe0ff');snd('evwin');},drop));
  sock.on('error',drop);sock.on('close',()=>{clearTimeout(timer);drop();});}
function mpRemove(c){const H0=MPH;if(!H0)return;const i=H0.clients.indexOf(c);if(i<0)return;if(c.authed)mpStoreChar(c);H0.clients.splice(i,1);if(c.authed&&H0.dedicated&&!mpRemote().length&&S&&MODE==='play'){if(H0.areas)mpLoad('ground');save();H0.savedAt=Date.now();}}
function mpDrop(c){const was=MPH&&MPH.clients.includes(c)&&c.authed;mpRemove(c);try{c.sock.destroy();}catch(e){}if(was)mpTell(c.name+' left the game','#cde');}
function mpKick(c){mpRemove(c);try{c.sock.end(mpJSON({t:'no',why:'The host removed you'}));}catch(e){}setTimeout(()=>{try{c.sock.destroy();}catch(e){}},1000);mpTell(c.name+' was removed','#cde');}
function mpScreen(c,m){if(Number.isFinite(m.w)&&Number.isFinite(m.h)){c.w=clamp(Math.round(m.w),320,4000);c.h=clamp(Math.round(m.h),240,2400);}}
function mpInput(c,m){const held=Array.isArray(m.k)?m.k:[],edge=Array.isArray(m.p)?m.p:[];c.keys={};for(const k of held.slice(0,24))if(MP_KEYS.includes(k))c.keys[k]=true;for(const k of edge.slice(0,24))if(MP_KEYS.includes(k))c.pressed[k]=true;
  const n=v=>Number.isFinite(v)?clamp(v,-20000,20000):0;Object.assign(c.mouse,{wx:n(m.wx),wy:n(m.wy),sx:n(m.sx),sy:n(m.sy),l:!!m.l,r:!!m.r});if(m.lp)c.mouse.lp=true;mpScreen(c,m);}

/* ---------------- chat and map pings ---------------- */
function mpPost(name,text){if(!MPH)return;const s=mpClean(text);if(!s)return;MPH.chat.push({n:name,s,t:Date.now()});if(MPH.chat.length>6)MPH.chat.shift();snd('ui');}
function mpGuestSay(c,text){const now=Date.now();c.says=c.says.filter(t=>now-t<5000);if(c.says.length>=4)return;c.says.push(now);mpPost(c.name,text);}
const mpRecentChat=()=>MPC?MPC.chat:MPH?MPH.chat.filter(m=>Date.now()-m.t<12000).map(m=>[m.n,m.s]):[];
function mpAddPing(x,y,name,key){MPH.pings=MPH.pings.filter(q=>q.n!==name);MPH.pings.push({x,y,n:name,t:6,key});snd('pickup');}
function mpGuestPing(c,m){const now=Date.now();if(now-c.pingT<700||!Number.isFinite(m.x)||!Number.isFinite(m.y))return;c.pingT=now;mpAddPing(clamp(m.x,0,N*T),clamp(m.y,0,N*T),c.name,c.key);}
function mpMark(){const w=mouseWorld();if(MPC){if(MPC.ready)MPC.sock.write(mpJSON({t:'ping',x:w.x,y:w.y}));}else if(MPH&&MPH.local&&MODE==='play'&&!modal)mpAddPing(w.x,w.y,MPH.name,MPH.local.key);}
function mpDrawPings(list){for(const q of mpPings){if(!onScr(q.x,q.y,20))continue;list.push([1e8,()=>{const x=w2sx(q.x),y=w2sy(q.y),ph=(q.t*1.6)%1;pring(g,x,y,Math.round(4+(1-ph)*9),'#ffe28a',0,2);pdisc(g,x,y,2,'#ffffff');txt(g,q.n.toUpperCase(),x,y-18,1,'#ffe28a','center');}]);}}
function mpEdgeArrow(dx,dy,label,col){if(Math.abs(dx)<W/2-20&&Math.abs(dy)<H/2-20)return;const a=Math.atan2(dy,dx),r=Math.min(W,H)*0.36,x=W/2+Math.cos(a)*r,y=H/2+Math.sin(a)*r;
  sc.fillStyle=col||'#ffe28a';sc.beginPath();sc.moveTo(x+Math.cos(a)*14,y+Math.sin(a)*14);sc.lineTo(x+Math.cos(a+2.5)*11,y+Math.sin(a+2.5)*11);sc.lineTo(x+Math.cos(a-2.5)*11,y+Math.sin(a-2.5)*11);sc.closePath();sc.fill();txt(sc,label,x,y+24,1,col||'#ffe28a','center');}
function mpDrawChat(lines,x,y){lines.forEach((m,i)=>{txt(sc,String(m[0]).toUpperCase()+': '+String(m[1]),x,y-(lines.length-1-i)*18,1,'#ffffff',null,Math.min(520,W-x-20));});}
/* who is in the area on screen (to draw), and who is elsewhere (to list) */
function mpRoster(){if(MPC)return MPC.heroes;if(!MPH||!MPH.local)return [];const me=MPH.local;return mpPlayers().filter(c=>c.p&&c.key===me.key).map(c=>({id:c.id,name:c.name,cls:c.cls,p:c.p,down:c.down,e:c.pets}));}
function mpDrawPets(c,list){const e=c.e;if(!e)return;const on=o=>o&&onScr(o.x,o.y,60);
  if(on(e.wolf))list.push([e.wolf.y,()=>drawCompanion(e.wolf,'wolf_c')]);if(on(e.jag))list.push([e.jag.y,()=>drawCompanion(e.jag,'jag_c')]);
  if(on(e.pet))list.push([e.pet.y,()=>{const q=pet;pet=e.pet;try{drawPet();}finally{pet=q;}}]);
  const b=e.beastE;if(on(b)&&!UW&&c.p.mount!=='beast')list.push([b.y,()=>{pring(g,w2sx(b.x),w2sy(b.y)+3,Math.round(b.r*VS)+2,'rgba(159,255,176,.55)',2);_hdDrawEnemy(b);}]);}
/* friends who are on the surface, wherever on it they are */
function mpFriends(){if(MPC)return (MPC.ground?MPC.heroes.filter(h=>h.id!==MPC.id).map(h=>({name:h.name,x:h.p.x,y:h.p.y})):[]).concat((MPC.away||[]).filter(a=>a.k==='ground').map(a=>({name:a.n,x:a.x,y:a.y})));
  return MPH&&MPH.local?mpPlayers().filter(c=>c!==MPH.local&&c.p&&c.key==='ground').map(c=>({name:c.name,x:c.p.x,y:c.p.y})):[];}
const _mpMap=drawMap;drawMap=function(){_mpMap();const list=mpFriends();if(!list.length)return;const s=Math.max(240,Math.min(W,H)-130),ox=Math.round((W-s)/2),oy=Math.round((H-s)/2)+10,scl=s/N;
  for(const f of list){const x=Math.round(ox+f.x/T*scl),y=Math.round(oy+f.y/T*scl);sc.fillStyle='#10303a';sc.fillRect(x-5,y-5,10,10);sc.fillStyle='#9fe0ff';sc.fillRect(x-3,y-3,6,6);txt(sc,f.name.toUpperCase(),x,y-9,1,'#10303a','center');}};
function mpDrawHeroes(list){if(!S)return;const all=mpRoster();if(all.length<2&&!MPC)return;
  for(let i=0;i<all.length;i++){const c=all[i],me=c.p===S.player,lift=all.slice(0,i).filter(o=>dist(o.p.x,o.p.y,c.p.x,c.p.y)<170).length*9;if(!me)mpDrawPets(c,list);list.push([c.p.y+(me?0.1:0),()=>{const x=w2sx(c.p.x),y=w2sy(c.p.y);if(x<-40||y<-40||x>BW+40||y>BH+40)return;
    if(!me){const p0=S.player,c0=S.cls;S.player=c.p;S.cls=c.cls;if(c.down)g.globalAlpha=0.5;try{drawPlayer();}finally{S.player=p0;S.cls=c0;g.globalAlpha=1;}}
    txt(g,(c.name+(c.down?' DOWN':'')).toUpperCase(),x,y-22-lift,1,c.down?'#ff8a8a':'#9fe0ff','center');}]);}}
/* the party list, with where each of them is, and arrows to those who are near but off screen */
function mpPartyHUD(here,away){let y=152;for(const h of here){panel(14,y,210,30,0.82);txt(sc,h.name.toUpperCase()+(h.down?' · DOWN':''),22,y+13,1,h.down?'#ff8a8a':'#9fe0ff',null,194);bar(22,y+19,194,5,h.p.hp/h.p.maxHp,'#ff6b6b');y+=34;
    mpEdgeArrow(w2sx(h.p.x)*PS-W/2,w2sy(h.p.y)*PS-H/2,h.name.toUpperCase()+(h.down?' DOWN ':' ')+Math.round(dist(h.p.x,h.p.y,S.player.x,S.player.y)/T)+'M',h.down?'#ff8a8a':'#9fe0ff');}
  for(const a of away){panel(14,y,210,30,0.7);txt(sc,a.n.toUpperCase(),22,y+13,1,'#8aa0b0',null,194);txt(sc,a.where,22,y+25,1,'#667888',null,194);y+=34;}
  for(const q of mpPings)mpEdgeArrow(w2sx(q.x)*PS-W/2,w2sy(q.y)*PS-H/2,String(q.n).toUpperCase());mpDrawChat(mpRecentChat(),14,H-118);}

/* ---------------- sending the world ---------------- */
const mpLists=()=>({enemies,projs,loot,traps,delayed,boulders,tele,waves,volleys,hrings,sfx,fsfx,wlfx,cballs,spores,tcloud,ctraps,cpatches,cbait,sproj,wardens,speech,holdGuards});
const mpVars=()=>({floodZone,locho,EV,bosses,legendE,nemE,P2,dunAct,huntEnt,siege,chimes,chimeT,gust,castR,convoy,RIFT,arenaC,arenaRun,dreamC,dreamRun,shellC,shellShake,whiteOn,ripOn,hawkEyeT});
/* the loaded area, as everyone in it sees it */
function mpSnapshot(key,full){const ids=new Map();for(const e of enemies)ids.set(e,mpId(e));const here=mpPlayers().filter(c=>c.p&&c.key===key);for(const c of here)ids.set(c.p,mpId(c.p));
  SEA=seaNow();const o={time:S.time,sea:SEA,mode:MODE,paused,uw:UW,sky:SKY,past:PAST,ice:ICE_ON,layer:LAYER?LAYER.id:null,L:{},V:{},heroes:here.map(c=>{const e={},own=c.pets||{};for(const k in own){if(own[k])mpId(own[k]);e[k]=own[k]?netPack(own[k],0,ids):null;}return {id:c.id,name:c.name,cls:c.cls,down:c.down,p:netPack(c.p,0,ids),e};}),
    away:mpPlayers().filter(c=>c.key!==key&&c.p).map(c=>({n:c.name,where:mpAreaName(c.key),k:c.key,x:Math.round(c.p.x),y:Math.round(c.p.y)})),chat:mpRecentChat(),pings:MPH.pings.filter(q=>q.key===key),ev:mpEvents.concat(MPH.notes),weather:S.weather};
  const L=mpLists();for(const k in L)o.L[k]=L[k].map(x=>netPack(x,0,ids));const V=mpVars();for(const k in V)o.V[k]=netPack(V[k],1,ids);
  if(full){const rest=Object.assign({},S);delete rest.player;delete rest.hv;delete rest.htgt;o.S=rest;}return {o,ids};}
/* only what is near a player is sent to them */
function mpCull(o,c){const r=c.w/(c.w<900?2:3)+600,near=e=>!e||typeof e.x!=='number'||Math.abs(e.x-c.p.x)<r&&Math.abs(e.y-c.p.y)<r,L={};for(const k in o.L)L[k]=o.L[k].filter(near);return Object.assign({},o,{L});}
function mpBroadcast(dt){const H0=MPH;if(!H0||!S||!H0.areas)return;H0.sAcc+=dt;H0.tAcc+=dt;H0.full-=dt;if(H0.sAcc<0.048||mpCtx)return;H0.sAcc=0;
  const remote=mpRemote().filter(c=>c.p&&c.game===S),done=new Map();
  if(remote.length){mpPoiIndex();const t0=performance.now();if(H0.tAcc>1){H0.tAcc=0;mpTerrainDiff();}
    let fresh=new Set();for(const c of remote)if(c.world!==S){c.world=S;c.sock.write(mpWorldPacket());fresh.add(c);}
    const full=fresh.size>0||H0.full<=0;if(full)H0.full=0.25;
    for(const c of remote){if(c.sock.writableLength>1.5e6||!H0.areas.has(c.key))continue;let snap=done.get(c.key);if(!snap){mpLoad(c.key);snap=mpSnapshot(c.key,full);done.set(c.key,snap);}
      const m=c.modal,pers={},view={};for(const k of MP_PERSONAL)pers[k]=c.pers[k];for(const k of MP_VIEW)view[k]=mpView(c)[k];mpLoad(c.key);
      c.sock.write(mpJSON({t:'me',id:c.id,modal:m?netPack(m,1,snap.ids):null,map:c.map,pers,view,arrow:c.arrow,inf:c.inf}));
      const theirs=mpCull(snap.o,c);if(c.ev.length)theirs.ev=theirs.ev.concat(c.ev.splice(0));
      const packet=mpPack(4,mpNode.zlib.deflateRawSync(Buffer.from(JSON.stringify(theirs),'utf8'),{level:1}));c.sock.write(packet);H0.bytes+=packet.length;}
    H0.sendMs=performance.now()-t0;}
  for(const a of H0.areas.values())a.mpEvents.length=0;H0.notes.length=0;if(H0.local)H0.local.ev.length=0;
  if(H0.local){mpLoad(H0.local.key);mpPings=H0.pings.filter(q=>q.key===H0.local.key);}}

/* ---------------- playing on someone else's world ---------------- */
function mpToken(){let t=mpPrefs().token;if(!/^[0-9a-f]{32}$/.test(t||'')){t=mpNode.crypto.randomBytes(16).toString('hex');mpRemember({token:t});}return t;}
function mpJoin(addr,code,name,cls){if(!mpNode){mpStatus('Multiplayer needs the NW.js version of the game');return;}if(MPC||MPH)return;
  let host=String(addr).trim(),port=MP_PORT;const m=host.match(/^(.*):(\d+)$/);if(m){host=m[1];port=+m[2];}if(!host){mpStatus('Type the host\'s address');return;}
  if(MODE==='play'&&S)save(); /* joining replaces what is on screen, so keep your own game first */
  const C0={state:'connecting',ready:false,dirty:false,last:0,rtt:0,rttT:0,heroes:[],away:[],chat:[],ent:new Map(),me:null,id:0};MPC=C0;mpRemember({name:mpName(name),cls,addr:String(addr).trim()});mpStatus('Connecting...');
  /* only the first reason counts: destroying the socket fires 'close' as well */
  let sock,timer;const end=why=>{if(MPC!==C0||C0.done)return;C0.done=true;clearTimeout(timer);try{sock.destroy();}catch(e){}if(C0.dirty){C0.state='closed';C0.ready=false;mpRemember({msg:why});location.reload();return;}MPC=null;mpStatus(why);mpShow(true);};C0.end=end;
  try{sock=mpNode.net.connect(port,host);}catch(e){end('That address is not valid');return;}C0.sock=sock;sock.setNoDelay(true);
  timer=setTimeout(()=>{if(C0.state==='connecting')end('The host did not answer');},8000);
  sock.on('connect',()=>sock.write(mpJSON({t:'hello',v:MP_PROTO,code:String(code).trim(),name:mpName(name),cls,token:mpToken(),w:W,h:H})));
  sock.on('data',mpReader(4e7,(type,body)=>{if(MPC!==C0)return;try{
      if(type===1){const o=mpParse(body);if(o.t==='welcome'){C0.state='joined';C0.id=o.id;clearTimeout(timer);mpStatus(o.back?'Welcome back':'Joined');mpShow(false);}else if(o.t==='no')end(String(o.why));else if(o.t==='rtt'&&Number.isFinite(o.ts))C0.rtt=Math.round(performance.now()-o.ts);else if(o.t==='me')C0.me=o;else if(o.t==='diff'){const A=mpArrays();for(const d of o.d)if(MP_LIVE.includes(d[0]))A[d[0]][d[1]]=d[2];chunkCache.clear();}}
      else if(type===5){C0.dirty=true;mpApplyWorld(body);C0.world=true;}
      else if(type===4&&C0.world&&C0.me)mpApply(mpParse(mpNode.zlib.inflateRawSync(body,{maxOutputLength:4e7})));
    }catch(e){console.error(e);end('Could not read the host\'s data');}},()=>end('Bad data from the host')));
  sock.on('error',e=>end('Could not connect: '+(e.code||'error')));sock.on('close',()=>end('Disconnected from the host'));}
function mpLeave(){if(MPC)MPC.end('You left the game');}
const MP_LAYERS=()=>({cave:CAVE_L,shell:SHELL_L,dream:DREAM_L,arena:ARENA_L});
function mpApply(o){const C0=MPC,me=C0.me;if(!S&&!o.S)return;
  /* entities first, so references between objects can be rebuilt */
  const byId=new Map(),prev=C0.ent,next=new Map(),shell=raw=>{const obj={};byId.set(raw._n,obj);next.set(raw._n,obj);return obj;};
  const E=o.L.enemies.map(raw=>[raw,shell(raw)]),Hs=o.heroes.map(h=>[h,shell(h.p)]),Pets=o.heroes.map(h=>Object.keys(h.e).filter(k=>h.e[k]).map(k=>[k,h.e[k],shell(h.e[k])]));
  const fill=(raw,obj)=>{Object.assign(obj,netUnpack(raw,byId));const old=prev.get(raw._n);obj.tx=obj.x;obj.ty=obj.y;if(old&&Math.hypot(old.x-obj.x,old.y-obj.y)<220){obj.x=old.x;obj.y=old.y;}return obj;};
  for(const [raw,obj] of E)fill(raw,obj);const heroes=Hs.map(([h,obj],i)=>{const e={};for(const [k,raw,pet0] of Pets[i])e[k]=fill(raw,pet0);return {id:h.id,name:h.name,cls:h.cls,down:h.down,p:fill(h.p,obj),e};});C0.ent=next;
  const L={},V={};for(const k in o.L)L[k]=k==='enemies'?E.map(x=>x[1]):o.L[k].map(x=>netUnpack(x,byId));for(const k in o.V)V[k]=netUnpack(o.V[k],byId);
  const mine=heroes.find(h=>h.id===C0.id);if(!mine)return;
  if(o.S){S=netUnpack(o.S,byId);forgeReg();}S.time=o.time;S.weather=o.weather||S.weather;
  const area=[o.layer,o.sky,o.uw,o.past,o.ice].join(),moved=C0.area!==area;if(moved){C0.area=area;chunkCache.clear();parts=[];nums=[];}
  ({enemies,projs,loot,traps,delayed,boulders,tele,waves,volleys,hrings,sfx,fsfx,wlfx,cballs,spores,tcloud,ctraps,cpatches,cbait,sproj,wardens,speech,holdGuards}=L);
  ({floodZone,locho,EV,bosses,legendE,nemE,P2,dunAct,huntEnt,siege,chimes,chimeT,gust,castR,convoy,RIFT,arenaC,arenaRun,dreamC,dreamRun,shellC,shellShake,ripOn,hawkEyeT}=V);mpPetsSet(mine.e);
  bosses=bosses||{};SEA=o.sea;MODE=o.mode;paused=o.paused;UW=o.uw;SKY=o.sky;PAST=o.past;ICE_ON=o.ice;LAYER=o.layer?MP_LAYERS()[o.layer]||null:null;
  S.player=mine.p;S.cls=mine.cls;for(const k of MP_PERSONAL)S[k]=me.pers[k];for(const k of MP_VIEW)S[k]=me.view[k]===null?undefined:me.view[k];S.arrow=me.arrow;S.inf=me.inf;
  C0.heroes=heroes;C0.away=o.away||[];C0.chat=o.chat||[];mpPings=o.pings||[];C0.ground=!o.uw&&!o.sky&&!o.past&&!o.layer;hazeFlags();
  /* what friends have walked past goes on your chart too */
  if(C0.ground)for(const h of heroes)reveal(h.p.x,h.p.y);for(const a of C0.away)if(a.k==='ground')reveal(a.x,a.y);
  const wasMap=mapOpen;modal=me.modal?netUnpack(me.modal,byId):null;mapOpen=!!me.map;if(mapOpen&&!wasMap)renderInk();
  if(CAVE&&S.dug)for(const i of S.dug)CAVE.m[i]=1;
  for(const e of o.ev){const [k,...a]=e;if(k==='b')burst(...a);else if(k==='n')num(...a);else if(k==='t')toast(...a);else if(k==='B')showBanner(...a);else if(k==='s')shake(a[0]);else if(k==='a'&&Object.prototype.hasOwnProperty.call(SND,a[0]))snd(a[0]);}
  if(!C0.ready||moved){cam.x=S.player.x;cam.y=S.player.y;if(!C0.ready){C0.ready=true;showHelp=0;updMinimap(true);}}}
function mpClientStep(dt){const C0=MPC;if(C0.state!=='joined')return;
  if(pressed.n)toggleMute();if(pressed.f1)showHelp=showHelp>0?0:60;if(pressed.f2)togglePack();
  /* photo mode belongs to this screen alone */
  if(C0.ready&&S&&S.player){if(pressed.o&&!photo&&!modal&&!mapOpen&&!paused)photo={t:0};else if(photo){updPhoto(dt);}}
  const now=performance.now(),held=photo?[]:MP_KEYS.filter(k=>keys[k]),edge=photo?[]:MP_KEYS.filter(k=>pressed[k]),w=C0.ready?mouseWorld():{x:0,y:0};
  const msg={t:'in',k:held,p:edge,wx:Math.round(w.x),wy:Math.round(w.y),sx:Math.round(mouse.x),sy:Math.round(mouse.y),l:mouse.l,r:mouse.r,lp:mouse.lp,w:W,h:H},str=JSON.stringify(msg);
  if(str!==C0.sent||now-C0.last>100){C0.sent=str;C0.last=now;C0.sock.write(mpJSON(msg));}
  if(now-C0.rttT>2000){C0.rttT=now;C0.sock.write(mpJSON({t:'rtt',ts:now}));}
  if(!C0.ready||!S||!S.player)return;
  /* smooth things out between updates from the host */
  const k=Math.min(1,dt*16),ease=o=>{if(o&&o.tx!==undefined){o.x+=(o.tx-o.x)*k;o.y+=(o.ty-o.y)*k;}};for(const e of enemies)ease(e);for(const h of C0.heroes){ease(h.p);for(const k in h.e)ease(h.e[k]);}
  if(!paused){for(const b of projs){b.x+=(b.vx||0)*dt;b.y+=(b.vy||0)*dt;}for(const b of cballs){b.x+=(b.vx||0)*dt;b.y+=(b.vy||0)*dt;}S.time+=dt;for(const e of enemies){e.anim=(e.anim||0)+dt;e.flash-=dt;}}
  const p=S.player;if(!photo){cam.x+=(p.x-cam.x)*Math.min(1,dt*10);cam.y+=(p.y-cam.y)*Math.min(1,dt*10);}cam.shake*=Math.pow(0.02,dt);
  updParts(dt);for(const t of toasts)t.life-=dt;toasts=toasts.filter(t=>t.life>0);if(banner){banner.life-=dt;if(banner.life<=0)banner=null;}if(!SKY&&!LAYER)reveal(p.x,p.y);updMinimap();updMusic();}
function mpGuestHUD(){const C0=MPC;mpPartyHUD(C0.heroes.filter(h=>h.id!==C0.id),C0.away);
  txt(sc,'PING '+C0.rtt+' MS · ENTER CHAT · MIDDLE-CLICK PING',W/2,14,1,C0.rtt>150?'#ff8a8a':'#9ab','center');
  const mine=C0.heroes.find(h=>h.id===C0.id);if(mine&&mine.down)txt(sc,'YOU ARE DOWN · A FRIEND CAN REVIVE YOU, OR YOU WAKE AT YOUR SHRINE',W/2,H/2-30,2,'#ff8a8a','center',W-30);}
function mpHostHUD(){const me=MPH.local;if(!me)return;mpPartyHUD(mpRoster().filter(h=>h.id!==0),mpRemote().filter(c=>c.key!==me.key).map(c=>({n:c.name,where:mpAreaName(c.key)})));
  if(me.down)txt(sc,'YOU ARE DOWN · A FRIEND CAN REVIVE YOU, OR YOU WAKE AT YOUR SHRINE',W/2,H/2-30,2,'#ff8a8a','center',W-30);}

/* ---------------- the F6 menu: drawn with the game's pixel panels and font on its own layer.
   Hidden inputs sit behind the text boxes, so typing, pasting and Tab work normally. ---------------- */
let mpMsg='',mpCls='ranger',mpMenu=false,mpChatting=false,mpHits=[],mpInputs=null,mpK=1,mpAddrCache={t:-1e9,list:[]},mpCopied=0;
const mpCv=document.createElement('canvas'),mc=mpCv.getContext('2d'),mpUIMouse={x:-1,y:-1};
mpCv.style.cssText='position:fixed;left:0;top:0;z-index:10;pointer-events:none';document.body.appendChild(mpCv);
function mpPrefs(){try{return JSON.parse(localStorage.getItem('tidebound-mp')||'{}')||{};}catch(e){return {};}}
function mpRemember(o){try{localStorage.setItem('tidebound-mp',JSON.stringify(Object.assign(mpPrefs(),o)));}catch(e){}}
/* ---- chat box ---- */
const mpChatOn=()=>mpChatting;
const mpCanChat=()=>(!!MPC&&MPC.state==='joined')||(!!MPH&&MODE==='play'&&!modal&&!paused&&mpHeroes().length>0);
function mpMakeInput(max){const i=document.createElement('input');i.maxLength=max;i.autocomplete='off';i.spellcheck=false;i.style.cssText='position:fixed;left:-500px;top:0;width:200px;opacity:0';document.body.appendChild(i);return i;}
function mpFields(){if(mpInputs)return mpInputs;const I=mpInputs={name:mpMakeInput(12),addr:mpMakeInput(60),code:mpMakeInput(6),say:mpMakeInput(60)},pf=mpPrefs();
  if(pf.name)I.name.value=mpName(pf.name);if(pf.cls&&Object.prototype.hasOwnProperty.call(CLASSDEF,pf.cls))mpCls=pf.cls;if(pf.addr)I.addr.value=String(pf.addr).slice(0,60);return I;}
function mpChatOpen(){const I=mpFields();I.say.value='';mpChatting=true;for(const k in keys)keys[k]=false;mouse.l=mouse.r=false;I.say.focus();}
function mpChatClose(send){if(!mpChatting)return;const I=mpFields(),s=mpClean(I.say.value);mpChatting=false;I.say.blur();if(!send||!s)return;if(MPC&&MPC.state==='joined')MPC.sock.write(mpJSON({t:'say',text:s}));else if(MPH)mpPost(MPH.name,s);}
/* ---- pixel widgets ---- */
function mpBox(x,y,w,h,fill,edge){x=Math.round(x);y=Math.round(y);w=Math.round(w);h=Math.round(h);mc.fillStyle=fill;mc.fillRect(x+2,y,w-4,h);mc.fillRect(x,y+2,w,h-4);mc.fillStyle=edge;mc.fillRect(x+2,y,w-4,2);mc.fillRect(x+2,y+h-2,w-4,2);mc.fillRect(x,y+2,2,h-4);mc.fillRect(x+w-2,y+2,2,h-4);}
const mpOver=(x,y,w,h,m)=>m.x>=x&&m.x<x+w&&m.y>=y&&m.y<y+h;
function mpBtn(x,y,w,h,label,cb,col,m){const hov=mpOver(x,y,w,h,m||mpUIMouse);mpBox(x,y,w,h,hov?'#24506a':'#14293a',hov?'#9fe0ff':'#6a8a9a');mc.fillStyle=col||'#6a8a9a';mc.fillRect(x+4,y+3,w-8,3);
  const k=textW(label,2)<=w-12?2:1;txt(mc,label,x+w/2,y+h/2+(k===2?9:6),k,'#ffffff','center');mpHits.push({x,y,w,h,cb});}
function mpField(x,y,w,h,input,hint){const on=document.activeElement===input,v=input.value,cw=12,fit=Math.max(1,Math.floor((w-22)/cw)),caret=on&&input.selectionStart!==null?input.selectionStart:v.length,start=Math.max(0,caret-fit),base=y+h/2+7;
  mpBox(x,y,w,h,'#061019',on?'#ffe28a':'#3d5566');if(on&&input.selectionEnd>input.selectionStart){const a=clamp(input.selectionStart-start,0,fit),b=clamp(input.selectionEnd-start,0,fit);mc.fillStyle='#2a5a7a';mc.fillRect(x+10+a*cw,y+6,(b-a)*cw,h-12);}
  if(v)txt(mc,v.slice(start,start+fit),x+10,base,2,'#ffffff');else txt(mc,hint,x+(on?18:10),base-3,1,'#567888',null,w-24);
  if(on&&Math.floor(performance.now()/450)%2===0){mc.fillStyle='#ffe28a';mc.fillRect(x+9+(caret-start)*cw,y+7,2,h-14);}
  mpHits.push({x,y,w,h,cb:mx=>{input.focus();const i=clamp(start+Math.round((mx-x-10)/cw),0,input.value.length);input.setSelectionRange(i,i);}});}
const mpDoJoin=()=>{if(MPC||MPH)return;const I=mpFields();mpJoin(I.addr.value,I.code.value,I.name.value,mpCls);};
function mpCopy(text){try{navigator.clipboard.writeText(text).then(()=>{mpCopied=performance.now();}).catch(()=>{});}catch(e){}}
/* the whole menu, top to bottom; returns where it ended */
function mpBody(x,y,w){const I=mpFields(),cx=x+w/2,l=x+18,iw=w-36;let cy=y+14;
  const rule=()=>{mc.fillStyle='#3d5566';mc.fillRect(l,cy,iw,2);cy+=12;},label=(s,col)=>{txt(mc,s,l,cy+7,1,col||'#99aabb',null,iw);cy+=13;};
  const lines=(s,col,k)=>{for(const t of wrapLines(s,k||1,iw)){txt(mc,t,cx,cy+7*(k||1),k||1,col,'center');cy+=7*(k||1)+5;}};
  txt(mc,'MULTIPLAYER',cx,cy+28,4,'#9fe0ff','center');cy+=40;
  label('YOUR NAME');mpField(l,cy,iw,32,I.name,'TYPE A NAME');cy+=40;
  label('YOUR CLASS WHEN JOINING');const ids=Object.keys(CLASSDEF),bw=Math.floor((iw-18)/4);
  ids.forEach((id,i)=>{const c=CLASSDEF[id],bx=l+i*(bw+6),sel=mpCls===id,hov=mpOver(bx,cy,bw,60,mpUIMouse);mpBox(bx,cy,bw,60,sel?'#1d3a50':hov?'#14293a':'#0a1420',sel?'#ffe28a':hov?'#9fe0ff':'#3d5566');mc.fillStyle=c.col;mc.fillRect(bx+4,cy+3,bw-8,sel?4:2);
    const set=SPR['pl_'+id];if(set){mc.imageSmoothingEnabled=false;mc.drawImage(set[sel?Math.floor(performance.now()/250)%2:0].n,Math.round(bx+bw/2-16),cy+9,32,32);}
    txt(mc,c.name,bx+bw/2,cy+53,1,c.col,'center',bw-6);mpHits.push({x:bx,y:cy,w:bw,h:60,cb:()=>{mpCls=id;mpRemember({cls:id});}});});cy+=70;
  if(!MPC){rule();label('HOST: OTHERS JOIN THE GAME YOU ARE PLAYING','#dde8ee');cy+=3;
    if(!MPH){mpBtn(l,cy,iw,34,'HOST AND PLAY',()=>mpHostStart(I.name.value),'#e8c35a');cy+=40;mpBtn(l,cy,iw,28,'OPEN A DEDICATED SERVER',()=>mpSpawnServer(),'#c06cf0');cy+=36;}
    else{if(performance.now()-mpAddrCache.t>3000)mpAddrCache={t:performance.now(),list:mpAddresses()};const ad=mpAddrCache.list;
      txt(mc,'JOIN CODE',cx,cy+9,1,'#99aabb','center');cy+=15;txt(mc,MPH.code,cx,cy+35,5,'#ffe28a','center');cy+=43;
      lines('YOUR ADDRESS: '+(ad.join('  OR  ')||'NO NETWORK FOUND'),'#ffffff');cy+=3;
      mpBtn(l,cy,iw,28,performance.now()-mpCopied<1500?'COPIED':'COPY ADDRESS AND CODE',()=>mpCopy('Address: '+ad.join(' or ')+'  Code: '+MPH.code),'#7fe0ff');cy+=36;
      const crew=MPH.clients.filter(c=>c.authed);if(!crew.length)lines('WAITING FOR FRIENDS TO JOIN','#99aabb');
      for(const c of crew){txt(mc,c.name+' · '+CLASSDEF[c.cls].name,l,cy+17,2,CLASSDEF[c.cls].col,null,iw-100);mpBtn(x+w-108,cy,90,24,'REMOVE',()=>mpKick(c),'#ff8a8a');cy+=30;}
      if(MODE==='title')lines('NOW START OR CONTINUE A GAME','#9fffb0');cy+=3;mpBtn(l,cy,iw,30,'STOP HOSTING',mpHostStop,'#ff8a8a');cy+=38;}}
  if(!MPH){rule();label('JOIN A FRIEND ON YOUR NETWORK OR VPN','#dde8ee');cy+=3;
    if(!MPC){mpField(l,cy,iw-118,32,I.addr,'HOST ADDRESS');mpField(l+iw-110,cy,110,32,I.code,'CODE');cy+=40;mpBtn(l,cy,iw,34,'JOIN',mpDoJoin,'#9fffb0');cy+=42;}
    else{mpBtn(l,cy,iw,34,'LEAVE THE GAME',mpLeave,'#ff8a8a');cy+=42;}}
  if(mpMsg){lines(mpMsg,'#9fffb0');cy+=2;}
  mpBtn(cx-90,cy,180,28,'CLOSE (ESC)',()=>mpShow(false));cy+=40;return cy;}
const mpTitleRect=()=>({x:10,y:H-46,w:236,h:36});
function mpDrawUI(){const cw=Math.floor(W*DPR),ch=Math.floor(H*DPR);if(mpCv.width!==cw||mpCv.height!==ch){mpCv.width=cw;mpCv.height=ch;mpCv.style.width=W+'px';mpCv.style.height=H+'px';}
  mc.setTransform(1,0,0,1,0,0);mc.clearRect(0,0,cw,ch);mc.setTransform(DPR,0,0,DPR,0,0);mc.imageSmoothingEnabled=false;mpCv.style.pointerEvents=mpMenu?'auto':'none';mpHits=[];mpK=1;
  if(mpMenu){const w=Math.min(520,W-16),x=Math.round(W/2-w/2),h=mpBody(x,0,w);mc.clearRect(0,0,W,H);mpHits=[];
    mc.fillStyle='rgba(2,8,14,.72)';mc.fillRect(0,0,W,H);mpK=Math.min(1,(H-12)/h); /* shrink to fit a short window */
    mc.translate(W/2,H/2);mc.scale(mpK,mpK);mc.translate(-W/2,-H/2);const y=Math.round(H/2-h/2);mpBox(x,y,w,h,'#0a121c','#6a8a9a');mc.fillStyle='#9fe0ff';mc.fillRect(x+4,y+3,w-8,3);mpBody(x,y,w);return;}
  if(mpChatting){const I=mpFields();if(document.activeElement!==I.say)I.say.focus();const w=Math.min(560,W-24),x=Math.round(W/2-w/2),y=H-188;
    mpBox(x,y,w,58,'rgba(10,18,28,.94)','#6a8a9a');txt(mc,'SAY SOMETHING · ENTER SENDS · ESC CANCELS',x+12,y+15,1,'#99aabb',null,w-24);mpField(x+8,y+21,w-16,30,I.say,'');}
  if(MODE==='title'&&!MPC){const r=mpTitleRect();mpBtn(r.x,r.y,r.w,r.h,'MULTIPLAYER (F6)',()=>mpShow(true),'#7fe0ff',mouse);}}
function mpAddresses(){try{const out=[];for(const list of Object.values(mpNode.os.networkInterfaces()))for(const a of list)if((a.family==='IPv4'||a.family===4)&&!a.internal&&!a.address.startsWith('169.254'))out.push(a.address);return out;}catch(e){return [];}}
/* the menu is redrawn every frame, so a change only needs the next frame */
function mpRefresh(){}
function mpStatus(s){mpMsg=s;}
const mpOpen=()=>mpMenu;
function mpShow(v){const I=mpFields();mpMenu=v;if(!v)for(const k in I)I[k].blur();for(const k in keys)keys[k]=false;mouse.l=mouse.r=mouse.lp=false;mpDrawUI();}
const mpLocal=e=>({x:(e.clientX-W/2)/mpK+W/2,y:(e.clientY-H/2)/mpK+H/2});
mpCv.addEventListener('mousemove',e=>{Object.assign(mpUIMouse,mpLocal(e));mpCv.style.cursor=mpHits.some(h=>mpOver(h.x,h.y,h.w,h.h,mpUIMouse))?'pointer':'default';});
mpCv.addEventListener('mousedown',e=>{e.preventDefault();if(e.button!==0)return;const m=mpLocal(e),hit=mpHits.find(h=>mpOver(h.x,h.y,h.w,h.h,m));if(hit)hit.cb(m.x);else if(mpInputs)for(const k in mpInputs)mpInputs[k].blur();});
mpCv.addEventListener('contextmenu',e=>e.preventDefault());
/* the title-screen button: take the click before the title screen sees it */
addEventListener('mousedown',e=>{const r=mpTitleRect();if(e.button===0&&!mpMenu&&!MPC&&MODE==='title'&&mpOver(r.x,r.y,r.w,r.h,{x:e.clientX,y:e.clientY})){e.stopImmediatePropagation();e.preventDefault();mpShow(true);}},true);
addEventListener('keydown',e=>{if(e.key==='F6'){e.preventDefault();e.stopImmediatePropagation();mpChatClose(false);mpShow(!mpOpen());return;}
  if(mpChatOn()){if(e.key==='Enter'){e.preventDefault();mpChatClose(true);}else if(e.key==='Escape')mpChatClose(false);e.stopImmediatePropagation();return;}
  if(mpOpen()){const I=mpFields();if(e.key==='Escape')mpShow(false);else if(e.key==='Enter'&&(document.activeElement===I.addr||document.activeElement===I.code))mpDoJoin();e.stopImmediatePropagation();return;}
  if(e.key==='Enter'&&mpCanChat()){e.preventDefault();e.stopImmediatePropagation();mpChatOpen();}},true);
cv.addEventListener('mousedown',e=>{if(e.button===1){e.preventDefault();mpMark();}});

/* ---------------- the dedicated server ---------------- */
function mpServerStep(dt){const H0=MPH;if(!H0||!mpRemote().length)return;const t0=performance.now();mpWorldStep(dt);
  if(mpSavePending&&S&&MODE==='play'){mpSavePending=false;if(H0.areas)mpLoad('ground');save();H0.savedAt=Date.now();}
  H0.acc+=dt;if(H0.acc>15){H0.acc=0;if(H0.areas)mpLoad('ground');mpSaveAll();}H0.ms=H0.ms*0.95+(performance.now()-t0)*0.05;mpBroadcast(dt);}
function mpServerUI(){const cw=Math.floor(W*DPR),ch=Math.floor(H*DPR);if(mpCv.width!==cw||mpCv.height!==ch){mpCv.width=cw;mpCv.height=ch;mpCv.style.width=W+'px';mpCv.style.height=H+'px';}
  mc.setTransform(DPR,0,0,DPR,0,0);mc.imageSmoothingEnabled=false;mc.fillStyle='#061019';mc.fillRect(0,0,W,H);mpCv.style.pointerEvents='auto';mpHits=[];mpK=1;
  const w=Math.min(520,W-16),x=Math.round(W/2-w/2);let y=10;mpBox(x,y,w,H-20,'#0a121c','#6a8a9a');txt(mc,'TIDEBOUND SERVER',W/2,y+32,3,'#9fe0ff','center',w-20);y+=44;
  const H0=MPH;if(!H0){txt(mc,mpMsg||'STARTING...',W/2,y+20,1,'#ff8a8a','center',w-20);return;}
  if(performance.now()-mpAddrCache.t>5000)mpAddrCache={t:performance.now(),list:mpAddresses()};
  txt(mc,'JOIN CODE',W/2,y+8,1,'#99aabb','center');txt(mc,H0.code,W/2,y+46,5,'#ffe28a','center');y+=60;txt(mc,'ADDRESS: '+(mpAddrCache.list.join('  OR  ')||'NO NETWORK FOUND'),W/2,y,1,'#ffffff','center',w-20);y+=20;
  const list=mpRemote();txt(mc,'PLAYERS '+list.length+'/'+MP_MAX,x+16,y+8,1,'#99aabb');y+=20;if(!list.length){txt(mc,'NOBODY ABOARD. THE WORLD IS PAUSED',x+16,y+8,1,'#99aabb');y+=18;}
  for(const c of list){txt(mc,c.name+' · '+CLASSDEF[c.cls].name+' · LV '+(c.pers.lvl||1),x+16,y+14,2,CLASSDEF[c.cls].col,null,w-120);mpBtn(x+w-90,y,74,20,'REMOVE',()=>mpKick(c),'#ff8a8a');txt(mc,mpAreaName(c.key),x+16,y+27,1,'#667888',null,w-40);y+=36;}
  txt(mc,'SAVED CHARACTERS '+Object.keys(mpChars()).length+(H0.savedAt?' · WORLD SAVED '+Math.round((Date.now()-H0.savedAt)/1000)+'S AGO':''),x+16,H-66,1,'#99aabb',null,w-32);
  txt(mc,'LOAD '+H0.ms.toFixed(1)+' MS PER TICK · SENDING '+H0.kbs+' KB/S',x+16,H-52,1,'#99aabb',null,w-32);
  mpBtn(x+16,H-44,w-32,28,'SAVE AND SHUT DOWN',mpServerQuit,'#ff8a8a');}
function mpServerQuit(){mpHostStop();try{nw.App.quit();}catch(e){window.close();}}
/* start a server in its own window from the menu */
function mpSpawnServer(){try{const exe=process.execPath,dir=mpNode.path.dirname(exe),data=mpNode.path.join(process.env.LOCALAPPDATA||dir,'TideboundServer');
  mpNode.cp.spawn(exe,['--user-data-dir='+data,'server'],{cwd:dir,detached:true,stdio:'ignore'}).unref();mpStatus('Server window opening. Join it with its code (address 127.0.0.1 on this PC)');}catch(e){mpStatus('Could not start the server. Run server.bat instead');}}
if(MP_SERVER){document.title='Tidebound Server';try{const win=nw.Window.get();win.resizeTo(560,500);win.on('close',()=>{mpHostStop();win.close(true);});}catch(e){}
  mpHostStart('',true);let lastT=performance.now(),lastKb=lastT;
  setInterval(()=>{const now=performance.now(),dt=Math.min(0.05,(now-lastT)/1000);lastT=now;try{mpServerStep(dt);}catch(e){console.error(e);}if(MPH&&now-lastKb>1000){MPH.kbs=Math.round(MPH.bytes/1024/((now-lastKb)/1000));MPH.bytes=0;lastKb=now;}},33);
  setInterval(()=>{try{mpServerUI();}catch(e){console.error(e);}},500);}

/* ---------------- hooks into the game ---------------- */
const _mpUpdate=update;update=function(dt){if(MP_SERVER)return;if(MPC){mpClientStep(dt);return;}
  if(MPH){const guests=mpRemote().length;if(guests&&!MPH.local)mpEnterShared();else if(MPH.local&&(!guests||MODE==='title'))mpExitShared();}
  /* title, ending: the host's own screen only */
  if(!MPH||!MPH.local||MODE!=='play'){_mpUpdate(dt);return;}
  /* sharing: the host is one player among the others */
  updMusic();if(photo){updPhoto(dt);return;}if(pressed.o&&!modal&&!mapOpen&&!paused){photo={t:0};return;}
  mpReadLocal();mpWorldStep(dt);if(!MPH||!MPH.local)return;const me=MPH.local;
  if(MPH.areas.has(me.key))mpLoad(me.key);if(me.p){mpPublish(me);hazeFlags();}mpPings=MPH.pings.filter(q=>q.key===me.key);for(const n of MPH.mine.splice(0))_mpToast(n[0],n[1]);SEA=seaNow();
  if(mpSavePending){mpSavePending=false;if(MODE==='play')save();}mpBroadcast(dt);};
const _mpRender=render;render=function(t){if(MP_SERVER)return;if(MPC&&!MPC.ready){sc.setTransform(DPR,0,0,DPR,0,0);sc.fillStyle='#061019';sc.fillRect(0,0,W,H);txt(sc,MPC.state==='joined'?'CHARTING THE WORLD...':'CONNECTING...',W/2,H/2,3,'#9fe0ff','center',W-30);}else _mpRender(t);mpDrawUI();};
/* while an area is being run, players take their turns separately */
const _mpPlayer=updPlayer;updPlayer=function(dt){if(mpInArea)return;_mpPlayer(dt);};
/* gathering needs the key held, so it only runs on the player's own turn */
const _mpCrKeys=crKeys;crKeys=function(dt){if(mpInArea)return;_mpCrKeys(dt);};
/* a spell stays with whoever cast it: they steer it, and it gives back to them */
const _mpCast0=castSpell;castSpell=function(id){const n=sfx.length;_mpCast0(id);if(mpCtx)for(let i=n;i<sfx.length;i++)sfx[i].own=mpCtx.id;};
const _mpBind=updBind;updBind=function(f,dt){const c=mpInArea&&f.own!==undefined&&mpHere.find(o=>o.id===f.own&&!o.down);if(!c){_mpBind(f,dt);return;}const n=sfx.length;mpWithHero(c,()=>_mpBind(f,dt));for(let i=n;i<sfx.length;i++)sfx[i].own=f.own;};
/* shared clocks (war, seasons, sieges, trade...) tick once, not once per area */
const _mpNem=nemTick;nemTick=function(dt){if(!mpAux)_mpNem(dt);};const _mpWar=warTick;warTick=function(dt){if(!mpAux)_mpWar(dt);};
const _mpTrade=tradeTick;tradeTick=function(dt){if(!mpAux)_mpTrade(dt);};const _mpCrew=crewTick;crewTick=function(dt){if(!mpAux)_mpCrew(dt);};
const _mpSeason=seasonTick;seasonTick=function(dt){if(mpAux)return;_mpSeason(dt);};const _mpHold=updHold;updHold=function(dt){if(!mpAux)_mpHold(dt);};
const _mpCast=updCastaways;updCastaways=function(dt){if(!mpAux)_mpCast(dt);};const _mpEcl=updEclipse;updEclipse=function(dt){if(!mpAux)_mpEcl(dt);};
const _mpTraitor=traitorTick;traitorTick=function(dt){if(!mpAux)_mpTraitor(dt);};
/* (area attacks, discovery and the like reach every player through eachPlayer in the game itself) */
/* enemies go for whoever is nearest in their own area */
const _mpUpdEnemy=updEnemy;updEnemy=function(e,dt){if(mpInArea&&!e.dead){let best=null,bd=1e9;for(const c of mpHere){if(c.down)continue;const d=dist(e.x,e.y,c.p.x,c.p.y);if(d<bd){bd=d;best=c;}}if(best&&best.p!==S.player){mpAs(best,()=>_mpUpdEnemy(e,dt));return;}}_mpUpdEnemy(e,dt);};

/* falling only affects the one who fell: friends can revive them, or they wake at their shrine */
const _mpDie=die;die=function(){const c=mpRunning()?mpCtx||mpPlayers().find(o=>o.p===S.player):null;if(!c){_mpDie();return;}if(c.down)return;
  if(RIFT){riftEnd(true);c.p.hp=Math.round(c.p.maxHp*0.5);return;}if(LAYER&&LAYER.onDie){LAYER.onDie();return;}
  c.down=true;c.downT=25;c.revT=0;c.p.hp=0;c.deaths++;mpTell(c.name+' is down! Stand next to them to revive','#ff8a8a');};
/* the shrine's travel list also offers to take you to a friend */
MP_FRIENDS=()=>!mpRunning()||!mpCtx?[]:mpPlayers().filter(c=>c!==mpCtx&&c.p&&!c.down&&c.key==='ground').map(c=>({name:'Join '+c.name,x:c.p.x,y:c.p.y,sec:secAtPx(c.p.x,c.p.y),friend:c.id}));
/* these belong to the surface: run there, not once more in every cave and sea */
const mpBelow=()=>mpInArea&&!!(UW||SKY||LAYER||PAST);
const _mpBounty=updBounty;updBounty=function(dt){if(mpInArea&&mpAux)return;_mpBounty(dt);};
const _mpHunt=updHunt;updHunt=function(){if(!mpBelow())_mpHunt();};
const _mpDun=updDungeons;updDungeons=function(){if(!mpBelow())_mpDun();};
const _mpVil=updVillages;updVillages=function(dt){if(!mpBelow())_mpVil(dt);};
/* fast travel moves only the traveller, and leaves everyone else's surroundings alone */
const _mpTravel=travelTo;travelTo=function(s){if(!mpRunning()){_mpTravel(s);return;}if(PAST){toast('You cannot fast travel across time. Return through a rift','#ffd88a');modal=null;return;}
  if(LAYER)layerExit(true);if(SKY)skyExit(true);if(UW)uwSurface(true);const p=S.player;let x=s.x,y=s.y+40,raft=false;
  if(s.friend!==undefined){const f=mpPlayers().find(c=>c.id===s.friend&&c.p&&c.key==='ground');if(!f){toast('They have left the surface. Open the list again','#ffd88a');modal=null;return;}
    const spot=[[0,30],[30,0],[-30,0],[0,-30]].map(([a,b])=>({x:f.p.x+a,y:f.p.y+b})).find(q=>canStand(q.x,q.y,11,0))||f.p;x=spot.x;y=spot.y;raft=f.p.mount==='raft'&&!!S.raft;}
  p.x=x;p.y=y;p.mount=raft?'raft':null;p.hook=null;p.dash=null;if(s.friend===undefined)S.shrine=s.id;modal=null;if(mpCtx)mpCtx.travelled=true;burst(p.x,p.y,30,'#9ff',180,4,1);mpTell((mpCtx?mpCtx.name:'You')+' travelled to '+s.name,'#9ff');save();};
/* everyone hears that the tide rose, wherever they are */
const _mpRise=riseStage;riseStage=function(why){const st=S.stage;_mpRise(why);if(mpRunning()&&S.stage>st)mpTell('The Great Tide rises: stage '+ROMAN[S.stage],'#7fe0ff');};
/* everyone earns experience into their own character */
const _mpXp=xpGain;xpGain=function(n){if(!mpRunning()){_mpXp(n);return;}mpXpPending+=n;};
/* the world is saved between turns, never with one player's pockets swapped in */
const _mpSave=save;save=function(){if(mpCtx){mpSavePending=true;return true;}return _mpSave();};
/* record what happens in each area, so its players can see and hear it */
const mpEv=a=>{if(mpRunning()&&mpEvents.length<120)mpEvents.push(a);};
/* messages and banners from your own actions are yours alone; on a hosting PC, only its own area is seen and heard */
const mpMine=a=>{if(!mpActing)return false;if(!mpActing.local&&mpActing.ev.length<40)mpActing.ev.push(a);return true;};
const mpHeard=()=>!mpCurKey||!MPH||!MPH.local||(mpActing?!!mpActing.local:mpCurKey===MPH.local.key);
const _mpBurst=burst;burst=function(x,y,n,col,spd,size,life,grav){mpEv(['b',Math.round(x),Math.round(y),n,col,spd,size,life,grav||0]);_mpBurst(x,y,n,col,spd,size,life,grav);};
const _mpNum=num;num=function(x,y,t,col,k){mpEv(['n',Math.round(x),Math.round(y),t,col,k]);_mpNum(x,y,t,col,k);};
const _mpToast=toast;toast=function(t,col){if(!mpMine(['t',t,col]))mpEv(['t',t,col]);if(mpHeard())_mpToast(t,col);};
const _mpBanner=showBanner;showBanner=function(a,b,col){if(!mpMine(['B',a,b,col]))mpEv(['B',a,b,col]);if(mpHeard())_mpBanner(a,b,col);};
const _mpShake=shake;shake=function(v){if(!mpMine(['s',v]))mpEv(['s',v]);if(mpHeard())_mpShake(v);};
const _mpSnd=snd;snd=function(k,gap){if(mpRunning()&&!mpEvents.some(e=>e[0]==='a'&&e[1]===k))mpEv(['a',k]);if(mpHeard())_mpSnd(k,gap);};
const _mpSeaWorld=seaWorldDraw;seaWorldDraw=function(list){_mpSeaWorld(list);mpDrawHeroes(list);if(MPH||MPC)mpDrawPings(list);};
const _mpHUD=uwHUD;uwHUD=function(){_mpHUD();if(!S||MODE==='title')return;if(MPC)mpGuestHUD();else if(MPH)mpHostHUD();};
const _mpEvMini=eventMinimap;eventMinimap=function(mp){_mpEvMini(mp);if(!(MPH||MPC))return;for(const h of mpRoster())if(h.p!==S.player){const [a,b]=mp(h.p.x,h.p.y);sq(a,b,4,'#9fe0ff');}if(Math.floor(S.time*4)%2)for(const q of mpPings){const [a,b]=mp(q.x,q.y);sq(a,b,5,'#ffe28a');}};
/* host-and-play saves the guests' characters as you go, and again if the window closes (a server does this itself) */
setInterval(()=>{if(MPH&&!MPH.dedicated)mpSaveAll();},10000);addEventListener('beforeunload',()=>{if(MPH&&!MPH.dedicated)mpSaveAll();});
/* a minimised host window gets no animation frames: keep the world running for the others */
setInterval(()=>{if(MP_SERVER||!MPH||!document.hidden||!mpRemote().length)return;try{update(1/30);}catch(e){console.error(e);}for(const k in pressed)delete pressed[k];mouse.lp=false;},33);
/* a reason for leaving, shown after the reload */
{const m=mpPrefs().msg;if(m&&!MP_SERVER){mpRemember({msg:''});mpStatus(m);mpShow(true);}}
