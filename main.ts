import*as f from'node:fs';let I=process.env.MAKEFUN_INPUT_DIR??'/input',O=process.env.MAKEFUN_OUTPUT_DIR??'/output',
N=v=>v===0?0:v,ty=v=>v===null?3:{number:0,string:1,boolean:2}[typeof v]??4,isE=v=>ty(v)===4,th=e=>{throw e},
[EV,EN,ED,NA,ER,EM,EC]='#VALUE! #NUM! #DIV/0! #N/A #REF! #NAME? #CIRC!'.split(' ').map(e=>({e})),
mn=Math.min,mx=Math.max,pf=parseFloat,BM=Date.UTC(1899,11,30),ck=s=>{if(!(s>=61&&s<=2958465))th(EN);return s},
tn=v=>{let t=ty(v);if(t!==1)return t===0?v:t===2?(v?1:0):0;let s=v.trim();if(!/^[+-]?(\d+(\.\d+)?|\.\d+)([eE][+-]?\d+)?%?$/.test(s))th(EV);return N(pf(s)/(s.endsWith('%')?100:1))},
tt=v=>{let t=ty(v);if(t!==0)return t===1?v:t===3?'':v?'TRUE':'FALSE';if(!isFinite(v))th(EN);return v===0?'0':String(Number(v.toPrecision(15)))},
tb=v=>{let t=ty(v);if(t!==1)return t===2?v:t===0?v!==0:false;let u=v.toUpperCase();if(u!=='TRUE'&&u!=='FALSE')th(EV);return u==='TRUE'},
ti=v=>Math.trunc(tn(v)),RF=/^\$?([A-Za-z])\$?(\d+)$/,rf=w=>{let m=RF.exec(w);return m?[m[1].toUpperCase().charCodeAt(0)-65,+m[2]]:null},
tz=s=>{let t=[],i=0;while(i<s.length){let ch=s[i];if(ch===' '){i++;continue}let m,rest=s.slice(i);if(ch==='"'){m=/^"((?:[^"]|"")*)"/.exec(rest);t.push([1,m[1].replace(/""/g,'"')]);i+=m[0].length;continue}if(m=/^(?:\d+(?:\.\d+)?|\.\d+)/.exec(rest)){t.push([0,pf(m[0])]);i+=m[0].length;continue}if(m=/^[A-Za-z_$][A-Za-z0-9_$]*/.exec(rest)){t.push([2,m[0]]);i+=m[0].length;continue}
let two=s.slice(i,i+2);if('<=,>=,<>'.includes(two)){t.push(two);i+=2}else{t.push(ch);i++}}return t},
ps=s=>{let t=tz(s),p=0,io=o=>t[p]===o,LV={'=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'&':2,'+':3,'-':3,'*':4,'/':4,'^':5},
ex=m=>{let l=sg();while(LV[t[p]]>=m){let o=t[p++];l=[8,o,l,ex(LV[o]+1)]}return l},
sg=()=>{if(io('-')||io('+')){let o=t[p++];return[9,o,sg()]}let x=pr();while(io('%')){p++;x=[10,x]}return x},
pr=()=>{let k=t[p++];if(!k)return[6];if(k[0]<=1)return k;
if(typeof k==='string'){let e=ex(1);p++;return e}
let w=k[1];
if(io('(')){p++;let ag=[];if(!io(')')){ag.push(ex(1));while(io(',')){p++;ag.push(ex(1))}}p++;return[7,w.toUpperCase(),ag]}
let u=w.toUpperCase();if(u==='TRUE'||u==='FALSE')return[2,u==='TRUE'];
let m=rf(w);if(m){if(io(':')){p++;let m2=rf(t[p++][1]);return[5,mn(m[0],m2[0]),mn(m[1],m2[1]),mx(m[0],m2[0]),mx(m[1],m2[1])]}return[4,m[0],m[1]]}
return[6]};
return ex(1)},AR={SUM:19,AVERAGE:19,MIN:19,MAX:19,COUNT:19,CONCAT:19,IF:23,VLOOKUP:34,INDEX:23,MATCH:23,LEFT:12,RIGHT:12,LEN:11,DATE:33,YEAR:11,MONTH:11,DAY:11},
sv=tx=>{let cs=new Map(),od=[],eg=new Map(),cyc=new Set(),mm=new Map();for(let ln of tx.split('\n')){let q=ln.indexOf('\t');if(q<0)continue;
let rf=ln.slice(0,q),ct=ln.slice(q+1),c=rf.charCodeAt(0)-65,r=+rf.slice(1),ky=c+','+r;
if(ct[0]==='='){cs.set(ky,{ast:ps(ct.slice(1))});od.push([rf,c,r])}
else cs.set(ky,{v:ct[0]==="'"?ct.slice(1):ct==='TRUE'||ct==='FALSE'?ct==='TRUE':/^-?\d+(\.\d+)?$/.test(ct)?N(pf(ct)):ct})}let df=t=>t===0?0:t===1?'':false,ir=n=>n[0]===4||n[0]===5,dm=n=>n[0]===4?[n[1],n[2],1,1]:[n[1],n[2],n[3]-n[1]+1,n[4]-n[2]+1],
cl=(n,o)=>{let[k,x,y,z,w]=n;
if(k===4)o.add(x+','+y);
else if(k===5)for(let r=y;r<=w;r++)for(let c=x;c<=z;c++)o.add(c+','+r);
else if(k===8){cl(y,o);cl(z,o)}
else if(k===9||k===10)cl(k===9?y:x,o);
else if(k===7)for(let a of y)cl(a,o)},
cv=(c,r)=>{let ky=c+','+r,ce=cs.get(ky);
if(!ce)return null;if(!ce.ast)return ce.v;if(cyc.has(ky))return EC;
if(!mm.has(ky))try{mm.set(ky,ev(ce.ast))}catch(e){mm.set(ky,e)}return mm.get(ky)},
cp=(a,b)=>{if(a===null&&b===null)return 0;
if(a===null)a=df(ty(b));if(b===null)b=df(ty(a));
let ta=ty(a),u=ty(b);if(ta!==u)return ta<u?-1:1;
if(ta===1){a=a.toLowerCase();b=b.toLowerCase()}return a<b?-1:a>b?1:0},
co=n=>{let[c1,r1,w,h]=dm(n),o=[];
for(let r=0;r<h;r++)for(let c=0;c<w;c++)o.push(cv(c1+c,r1+r));return o},
lk=(v,ls,tp)=>{let fd=-1;
for(let i=0;i<ls.length;i++){if(ty(ls[i])!==ty(v))continue;let c=cp(ls[i],v);
if(!tp){if(!c)return i}else if(tp>0?c>0:c<0)break;else fd=i}
return fd},
ev=n=>{let[k,x,y,z]=n;
if(k<=3)return k===3?null:k?x:N(x);if(k===5||k===6)th(k===5?EV:EM);
if(k===4){let v=cv(x,y);if(isE(v))th(v);return v}
if(k===9||k===10)return k===10?N(tn(ev(x))/100):x==='+'?ev(y):N(-tn(ev(y)));
if(k===7)return call(n);
let l=ev(y),r=ev(z),o=x;
if(o==='&')return tt(l)+tt(r);
if(!'+-*/^'.includes(o)){let c=cp(l,r);
return o==='='?c===0:o==='<>'?c!==0:o==='<'?c<0:o==='>'?c>0:o==='<='?c<=0:c>=0}
let a=tn(l),b=tn(r),w;
if(o==='/'){if(b===0)th(ED);w=a/b}
else if(o==='^'){if(a===0&&b===0)th(EN);if(a===0&&b<0)th(ED);w=Math.pow(a,b)}
else w=o==='+'?a+b:o==='-'?a-b:a*b;
if(!isFinite(w))th(EN);return N(w)},
call=n=>{let f=n[1],A=n[2],ar=AR[f],L=A.length,[a0,a1,a2]=A;if(!ar)th(EM);
if(L<(ar/10|0)||(ar%10<9&&L>ar%10))th(EV);
if(ar===19){let ns=[],c=0,o='',C=f==='COUNT',T=f==='CONCAT';
for(let a of A){if(ir(a)){for(let v of co(a)){
if(C){if(ty(v)===0)c++}
else if(isE(v))th(v);
else if(T)o+=tt(v);
else if(ty(v)===0)ns.push(v)}}
else if(C){try{let v=ev(a),t=ty(v);if(t<3){if(t===1)tn(v);c++}}catch{}}
else if(T)o+=tt(ev(a));
else ns.push(tn(ev(a)))}
if(C)return c;if(T)return o;
if(f==='MIN'||f==='MAX')return ns.length?(f==='MIN'?mn:mx)(...ns):0;
let s=ns.reduce((a,b)=>a+b,0);if(!isFinite(s))th(EN);
if(f==='SUM')return N(s);if(!ns.length)th(ED);return N(s/ns.length)}
switch(f){
case'IF':return tb(ev(a0))?ev(a1):L>2?ev(a2):false;
case'VLOOKUP':{let v=ev(a0);if(v===null)th(NA);
if(!ir(a1))th(EV);let q=ti(ev(a2)),ap=L>3?tb(ev(A[3])):true,d=dm(a1);
if(q<1)th(EV);if(q>d[2])th(ER);
let i=lk(v,co([5,d[0],d[1],d[0],d[1]+d[3]-1]),ap?1:0);if(i<0)th(NA);return cv(d[0]+q-1,d[1]+i)}
case'INDEX':{if(!ir(a0))th(EV);let d=dm(a0),z=ti(ev(a1)),hz=d[3]===1&&d[2]>1;
let c=L>2?ti(ev(a2)):hz?z:1,r=L>2||!hz?z:1;
if(r<1||c<1)th(EV);if(r>d[3]||c>d[2])th(ER);return cv(d[0]+c-1,d[1]+r-1)}
case'MATCH':{let v=ev(a0);if(v===null)th(NA);
if(!ir(a1))th(EV);let t=L>2?ti(ev(a2)):1,tp=t>0?1:t<0?-1:0,d=dm(a1);
if(d[3]>1&&d[2]>1)th(NA);
let i=lk(v,co(a1),tp);if(i<0)th(NA);return i+1}
case'LEFT':case'RIGHT':{let t=tt(ev(a0)),n=L>1?ti(ev(a1)):1;
if(n<0)th(EV);return f==='LEFT'?t.slice(0,n):n?t.slice(-n):''}
case'LEN':return tt(ev(a0)).length;
case'DATE':{let p=A.map(a=>ti(ev(a)));
if(p[0]<1900||p[0]>9999)th(EN);return ck((Date.UTC(p[0],p[1]-1,p[2])-BM)/864e5)}
default:{let dt=new Date(BM+ck(Math.floor(tn(ev(a0))))*864e5);
return f==='YEAR'?dt.getUTCFullYear():f==='MONTH'?dt.getUTCMonth()+1:dt.getUTCDate()}}};
for(let[ky,ce]of cs)if(ce.ast){let o=new Set();cl(ce.ast,o);eg.set(ky,[...o].filter(k=>cs.get(k)?.ast))}for(let ky of eg.keys()){let sn=new Set(),st=[...eg.get(ky)];while(st.length){let x=st.pop();if(x===ky){cyc.add(ky);break}if(sn.has(x))continue;sn.add(x);for(let y of eg.get(x))st.push(y)}}return od.map(([rf,c,r])=>{let v=cv(c,r),t=ty(v);
return rf+'\t'+(t===3?'0':t===0?(isFinite(v)?String(v):'#NUM!'):t===1?JSON.stringify(v):t===2?(v?'TRUE':'FALSE'):v.e)+'\n'}).join('')};
for(let id of f.readdirSync(I).sort()){let d=O+'/'+id;f.mkdirSync(d,{recursive:true});f.writeFileSync(d+'/values.txt',sv(f.readFileSync(I+'/'+id+'/workbook.txt','utf8')))}
