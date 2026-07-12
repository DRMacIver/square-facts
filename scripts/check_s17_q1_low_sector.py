#!/usr/bin/env python3
"""Rigorous Farkas check for the full low-sector Q1 obstruction.

Let ``d = 23/30``, ``rho = 23/600``, and let

    P_ij = q + d (i,j),             q in [0,d]^2.

Consider four closed unit squares in the side-``23/5`` container.  Give Q2,
Q10, and Q12 the exact frames used by
``check_s17_q1_fixed_frame_axis.py``.  Give Q1 the frame

    u1 = (sqrt(1-s^2), s),   v1 = (-s, sqrt(1-s^2)),
    -1/20 <= s <= 1/20.

Suppose Q1 owns P42,P43 to depth rho, Q2 owns P31,P32, Q10 owns
P53,P54, and Q12 owns P03,P04.  This checker proves that Q1 cannot be
interior-disjoint from both Q2 and Q10.  It uses no point misses,
active-face equalities, or other pairwise separations.

The interval ``[-1/20,1/20]`` is covered by twenty exact rational intervals.
For each interval and each of the 4 x 4 separating-axis branches, an embedded
nonnegative integer Farkas certificate is checked using outward rational
interval arithmetic.  All possible values of ``sqrt(1-s^2)`` on the interval
are enclosed.  Coefficient cancellation is not assumed: the exact worst-case
residual over the phase and center boxes is added explicitly.

The certificate table was discovered with HiGHS, normalized, and rounded to
positive integers at scale 10^9.  Discovery is not trusted by this checker;
every one of the 320 rounded certificates is verified from scratch.  The
compressed table is authenticated only to catch accidental edits.  Python's
standard library is the sole runtime dependency, and a failed assertion
invalidates the certificate.
"""

import base64
import hashlib
import importlib.util
import json
import zlib
from fractions import Fraction as F
from math import isqrt
from pathlib import Path


if not __debug__:
    raise RuntimeError("certificate assertions require Python without -O")


HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location(
    "fixed_axis", HERE / "check_s17_q1_fixed_frame_axis.py"
)
Q = importlib.util.module_from_spec(SPEC)
assert SPEC.loader is not None
SPEC.loader.exec_module(Q)


PIECES = 20
CERTIFICATE_COUNT = PIECES * 16
CERTIFICATE_WEIGHT_COUNT = 2020
CERTIFICATE_SHA256 = (
    "4f6dc3dc1412f42798cfca1710fd0ca2e89a927da7ba5c59605729cebd7a4913"
)
CERTIFICATE_DATA = """
c-p;P%Z}|jZvB@#?VW~5QKIw@8C+y~a0fjI&;fc7AOZ6GS+qp?ajaeTcA*X~(5<Sn%;yqGQSz@}fBf^m{`VKX{uF
-wBmDKZKVJJE{M-HqwEICkJ`#_QM0;fXMR@(0;%*ZAiR}J{Uw?-E-`G!NJ28F`Y5OPkgB|((2W{H_`Op6*3jO~u{
`dd>@vnd3)qnl{KgNLn`uo5C@z?9uuV4BS)mXV^49hDfr6QUmM)g%$l}MtEKzov4zh?VWqE`{(swJxp<BNj-v#}h
;=~b(QsxcHB=FQOPuwQ2)DrA41_Yap>;u?vW7OE&JXig=!_ii7=Ye+OwibU-->#)6sB#X1Oc}-`&#*lK9#(a!Spw
gL-90Iu4&OB?)CG#LcYEg;Wc(0HRCW@)kv=haSJEKaBN|GAb9)~DOT}X_-i()TldzcS@KzlXuUQKd*{D!D8b1af;
EuqgGOW>?RCyJ0;dU?piUV!=c$)e<<u@P!?GsUV}&kc7Ke<N*63fv`7hPRYvF(H`VmznBIOOQf2^|u}sH|JpyP>C
=Ys*;+3*5MEO2ftvqLXo*FuPI4Db*`ORld;6yn1uin9!wKvQ%DK6ktWRciMca7hL8PW4^s!r;ddzY`_mvyBo)$3X
HS2rQeqLRh10iCc2vzqz<fjgHW|#AAz=#Ys4tRPw4;8BHKf80d^skG6dm<r#d5)P8TG+GP<5bwAG%eiQk0XNS~XE
DEVWxT7Y@qNt$KZMv1*Q-*cX>|=%`Nuw37R%kCzI#<<7i$8DzsV)GwM#$d^$cugZCm>|*5$iJzkWR!zKD(*@L@ih
4m$NKaUNX7Ep1&lDlI^zx92y#UWpKh%K5-Y3J%lyeMI)bHZ&sJ|gaUonRiBuEEB%7rO#NBx*m3T-txL;V>K9rbHw
P&!cGhd<~a3+hv-Q9_57TobD=aa!?Tj|jC^o0MnFCe8_eFh%_~u`@e{kNsf}QwPhrg8G}M4fU~t+RJCC|5l~MA(J
9j`WDKLs@VvbZ^*x)egr&WF)fbz8Sup&_<(DIkV8kfi`9$si1jo6Ve+e}pP*Qc1ND74tQzr{YCf}S0kc`SITtYks
$Ak~)#E{vbkqnB@F-#(cGQm<5sIdIAN55<!;1Qd0zyr3g8B&}N0@LG^&|eehdw5Xu#gx&Mg5JMc(10fQGYIKvXBy
@%uBS<pg2(CL??=nTY7oO#9n|WsLvWo#eXA5$q5N9Pf&k|-%)=h1@1yM)Eawg9JnMB=|G5S;l!0^s6XSO0ikd~0G
+yxtivDl4?}%RS5|1LA&2O(e#tp;Y->viCT^~AhWet(>|=)dZQ_CYK78yCdzd;{&Lz}epI#zr<QSnzi|?wGC}YXs
D&IocQ8gO@^9}iT)CUz1a&^?Nw$4^ZeUPo>u|8H~ytj^6A8DmlidRuTbFkIUQQwEdsuMxNbZXT|CQ}a5tvV*caJB
03;9}Kmp<Ib>)jo98M}m%om+zxK)@>wY#Zh1Jhgf?jsE>TftmQK5BXN^v0454rNTd%@f2$_mtLXyjPepAro2WUDn
Ju#I(dj`Ea!W4{nb-^P4D}<N4QcEs7nKBvNi)=U@pshUkfJX{DtNqhi$T;Mvi8!7mI~C@G6TXX4;}S0q6mPWqrMM
+&_5Q`w~S6(R8%s6OGbsqpdt2%umr?UIpitoXXLv<%7ocIu`@e{kNsf}QwPhrg8G}M4O=4wlItv@ey>s@uA~z9TP
QoIW-DO6A^(Q@4EVyz;J{~9tgOAlW3h}XRR_L^r762FA<C&pe>7i4{bFlM9jM=j!>X|alyX|P6r><2r=G!5v7lpP
)#Je>t5U3CX{lJ5RgYmueK24)Cbv-^>vl$DI})9s@b55-^(}vj8m^)~sI+BbSh<lH^QWl4Q4{agbOH6JqPCd{5(y
zWdLqp)2z5^sA-DAMkcqtjPf(u_oJ-L`cM241Tfk3Izl+~de<cO(0+57wQU^jr`dYfQv|?4vK(84P&Uomkj}?OgM
Mr%f{-A#>sLx2|f_Bu$8lRRG0?dLMBuGoW$520I%4Htw<5wVK7VGzkJ=Pz?$NsQ~se|QQLjCn=!`4(O4~xI4QUry
8krU~+P<BwwR=|8i{vGu>BNSND^ab^?G*M<p{elEAJL<!EFxiOp6JkAR{&K9Z0wJ!uxjr0LjpQ+wdTQ0NYL?VvnW
gF{Wt7y{2N$cxh)c<C)jo98r{%rrKI*eoM`IbA8U;x-r3vb5qL5qt=Mw6}9;gP-XxT`V`XTCX)x>)>T|oV*sBLB}
W=QhYXGSccHOYx0<d$9@GO-un8S3Nl%ypoCA*+bQ8S1<EJL+#p(H925qfzPx3X1k1$wX0NPbp4|9uppV(Ss35ba~
~?@CW^4LHz&#P)B`RF=}<xuU67?)K_p?-5-8qHd8=S7-r1&i3jTY@UcJaVd`KxS5SZR^n$IhlU^<3yDFuS0#>Z5-
$L0@H5&o*4f!|JCry@iu%mv)!rC>93`AneEo3#K5fhZYI2r0I?5iiVS5UtML>!`y`aT?1ZShw;k7bw&LaJW3MCPk
7^DwM>Jh)_4$iSugYt~^$eE?S|Dd=s~56Ism`R<i9vq-6|6Vxvhl-l<E71Sp%l<QLPGf_k%F_%wKf1@VetLXyjPe
pArb5g9-j-H7DHg&UYxGF+!>E$64djX!IJ|(iAg^@TgA#I=a@C@-g>aV20T`;hS-ZwZS;-Uq-4E2ju$>&9n84n%x
Az3h?j`}|QLH{t+kD9o(a~QO!z$rY|hwmW!PaXB)4k5~HH#g(YZI5||`fXxQY{u}hKkQ-ZU^$mie|>tv*2ty$j?h
h&A~|Z0e+y+t)ocXJH{{<@pDhg1=%`;1`)9B45F+y2N`gi-XwJPGz)&BSr7G7^A9-ieG*G_}hgBmurbz}1`>)EOT
eY+ehhf#@!B$JN#hH>@wGSQjZBc73aTE1Z2r;+qk!4c@qUkL?XQ&VQDqXJY+a`~Bkz4sf;-_`}t(thRrVFS)6*bw
)heSNnKz%EAu!Ivu$Su7*WMVJC6VwM#BO<4<ga~ZDhpDHi-^K5!zmfuX2_+!K@d^*}hG8)!AVy8SbL$NCXFPP&$4
sFoQh77{LH}4#KUqVebZD`ji_q%;_NP*N=Vl>mhU00&QntW0@)Y&k#NN3%hL8PW4^s!rxrF-b(+jp%MV6musQ*@_
coY)T^eu!PHM5Z~-w=NTeN9odh{IlB1hLd%kF966ZF(8(Wn{+0UgF5Ga2VL-s(wX066)yS@!@LINW+=WY&u$1uZ5
Im(}7KNd9`VOaKTrsQnqY4y!x<Xen4m%T2J&%%tyjx8-l*z!L8u`G{JnV2C35JZv9}9PO806t;#~;r+u4SHSu0eU
t|7U)HXAMTBPEm=%VJArJg84Zt3MA6MF%kVScpA3y-x*0nH>d!+aNi$NUW``pQ`B#q(lByGZz`qoB2O!n~#xj~NT
TyO}f>-}G9CKj<C{<a3eOw@nL{Nvjog$d3e^N})r3l!z>6%B->?5#R~4ePR#v$MCT`>{04qI9DKl^R#IpCk-jiiu
&(WY9}aS?Yl!y2|H+JD__1L{$A6!oZWY(tn19WcOCNWctIn}XlBYWjYu~mbmCkuAJD=Qm4>mcL$_(M<}5jFN{hK5
#Nb|XO4;^!Hf0rmZZT;VV6P67_Msy_5|{YF`7E(8Bgx=BVQo|@v-4TDUqR_|l)q3($#YpT68Y2G&Q?pj*U|;VpGl
e^f{M9Xn72$E1PGVvi5}#ZS|0MSm*4MzFIL{DtZ~o{#fJGdu1ntme<cOJLdu25#%8v?vW|fv7t+z+`nwa(Sm=N+*
26q@amVoIoMXZJkg-_wJxq;i2hbevp?LDb4y9O_tIl|>5SY*u@0W?AFK%P_*ctW^b+DUDc)vcq<Q~M<-8+NT_ZqF
XZk7BkgdH@ql`r2AfAe_YJwT8yVV;KC`yUMNvHEFRd$g-Ae&v3%8Gea*Uzs$5w5;AlYQM~pPfglh%BdY5%Im1VLj
!*X_ONa3=W7k@3nH9AlU7YjlG4@fTWU16II3^deUA0e5D+JhzC>H;Z(#jQ$~G|q`?>*Ot_&HZD_H+VB@a2+3GWQ(
K|?5`yEGeWr93;4HALUhZ$n8opoc`#sA^X$(vGS&;=pM!XUf5-Y9mmtWvyzr;ZJ#m!92sF)uUQP_LCeANHRhj>bt
h2;5wJt8C<JPr+!BL4Ca@Ky@g{PK6ityjN{RSz5vsBP_(5RvC?$Y_6v1dZ~-ZO4`BzzY{bhqq~Cm9Q{*^~V!Z`Bx
Cz(bjXJjKnVk)kXEV__P<|a=Liu-@s#TP@Hyy)UlVR>@qFOm2NGNX4KI-q_pq~_R#LlXL(~-_BM=UbWP#)oatobU
+gGSNfJqbx4)Nt%bjztsRNt4ZYuGes8Qnrb~znx<BiIbR%rYj|!H!69^!A^K*C~pUiWL=tau!`n1oOjVX%CD5<S5
C;|JoUBi!N~pOQ)v}@;%SJh@9H-i5FnFFXC3~OS1c%>GqnS|MuC>~s2S#n(vnx>)N&)LG(&j^tn`-4GfvyY-iJSi
&)r}v<9IZo3n;%;G(6ervmsAI=C|q$wj-<Mdk8xyW+Ps{A^q;_oTN~xm(UKO&@gB$A7o{_(T-P;)*|R}uh|SQ!u)
g(%7O}#pdM3@^y@)>+k!%jV9mj4L=0`z-eDAfvOg=<!6$7`qgAbti`7~tFi&=fzm$tG4;t-m5$X1w>B07_U^$9l*
{j^jd}DidDrKA4P8b#D5o2SuPn%B6H@mZMRPvC6o$yXz-Wq7N!;%pV`z;L?Phs9g-_dVFNp9^fiP=jT2t{L|E-3@
sEYlcw#)6kJIHuMQ-AWmK_)~7N;Jm1vE$nb&M=Qv2KHH(E(qF;W(p2-T;Z!ZFp*qF+W#Tl5@Zobm*vdE_ZRl$_-D
w&yjl`98R<n7pPGG#9N2Ko|?4X#9c=?9(yR)kWD&A7|9_}Jy)sj4%w-XV_6G!dBV%XyE*$uDZ{Jg`=S_>fh-sq+X
$^(_t2D5_DDuv|5P9Jrghn0TPeJLg6iePrFR<TvArZ}HU&3v_J0~*!j==Pl+G+&C{fTy*1Fsydo{&Mr>RLV9n3t7
v#PaKfgmeVFbxuKGW9PEU5hVy_u3tfFKLQwvu1;<72IKNVYxs!EYC*PvPudr+kfK4L3q4Ny=W-N5{%R#iAoLtb)h
d<>O3(m7yZOa)Do`qhHUvR!MRyfD`X!V>ljpr3;P_j%o?GyWoHipmrU@PNzw4n<)ztyzW%t-pJD129)w&S0u>h}<
~SIkztd_(%ZHqR-S5U;?U-LtUX3xx%QYmpW1)UIff0e73>HJqQHAF(sYlC@t{!omos^Xc&sFdMWTn#EhjsJ+7u2!
C?6N^FU*VRYHUpV*30Gn_{%6E2r+>|#S$gSvg!2S=;0AX!gD^0TP${ToNCrc%blicB_C8WS^EESql2Hz%v!sN^9B
JK>$+JUlj56&Y&=94GR$?Z!p#IKNVYxvQO~Q^)zFS%PoFTC<=%Jw?Cp?pT!_uLotLX6?hDa*GA$?Sy4Nl8h;Bh4A
V;fGG>b&S`>O*D$*dR1txfX*WinIAq6pA3pbkt&HQ*hA!azR@0C_79UA<3a9VXnTu8S3x5w`d&O+U%QvLoabB^Gw
tGLnggd0~+zT}ZcWUix8=TJ!032?!8D7Kr`RQ=B`$MF6{Aa~K;dFX9T-i=GdIQ%Ob(~+0=iR?KK@_=kmC<9lG%<<
J;(2>X33L_b!5rk|ag4?X7bhUgGY9v>bx^(BxHw@dWt%t}rmXQiqU6x;|NZLTgf}XA$iYr{XE+bCE76GOm8_9vdV
JPJ-_dVF3A{wC?IDdQ7f|dslNDxQAy3a1O<CyZXNP=i^p^TD{3*9EoTs)u*l{j1wQf=4w17=bj`PUl(&)najZ>^p
D(x1+Q%;wO)mOAJeC`KZ8ONgyeGR8OO<RduWPUl?dv#{J;4KZ&J|yg*n2mV(hV+}WN4qpC#Vd6iXgP2k+puaE*w^
(MT-#QTxeT{ihu3g^e)p4kSxUWOI7hOJlhWzcPZoXHO+W1|W7OVZTi>7DizXS~2S*+YoJIHT_S;jOR|<Nu%ZQ9d{
A}z$sXn+C4H<tzxFrt9h02X<(WX+y#JK`BY4pITmQ1qgq<?cO+8dQT<X|VfGn@~0bF4cC>=oe-r98!X-Cl{dr35$
+$c&Oll&colI?g9DXOt=Wm3LR76<Ka>Tcg}Q{3*9saNcTC{nG)Z*aex@cOoifJCM^kE#}oai|6gaVB5HwaoQ&K;?
WpB_k*pB<I#pL;QUt8#g2(^yYl}WPT#2$K#ue-rtcx_pqPz#`G)j6&Lf_W8q*cHTW-T2`><vCWC)L-4p<QT!4KIF
ui^asW>-66Ag#NjzN{Fev^f{Dz1TG`JJjB}HAWrhZISxm)?=|Yt0FQspn(@Uy&a+2!SP-vyMpr!65EU0H4+alJw|
M2+w*=!lBLEsE<K(~*(Oeuz_vqXS>ig0SMEH1qmqXl?1XoM^VWBqlKP&m^_o+6;4_?e(RcLQPy#Q3MMPHL|6I;n*
AeAHI%6y2cmJEQ;88BZy<BBPxqbLkZn5BeuGW;<;G|j$U2#tF3!}erY8_XlmRbL(U0`e<O`5iqV`3fsqht8o54JL
nM;rPYPIsCvwn3cI^h)9P>P*Wa21?&U*j_PP@$wDnH)ppqpFyKsfjhfUua1i!k>HS>WEeOP7G-Uo-wdze{QSEO_L
&AQ{k}ars1f_!=f8cnAt_R7_4~WWsJ#OVTKwdjCP<{Q#O2_1n-Ws#OXDfdBerYTMPI>rOpL^TsfRB19UpwsL@Xa?
8aD}GwYl+0lc|(#;$WY+8D9oLWGA-kcjb#FZ&dP-gPrisaNbVFjm`-;LV#M*wBN=>?>N6wV$l$wU6UUjLXyxgP+Q
Q?zW7n6@%)U1j`Mc)VdAkn>BFCLiv{PwT8O>hq}n%_wCDG1$KhhXW2e{=P5hfxsEU2ztzE%>it}w^@2ecc=YFu2a
Xi}41)Se%8tad3y4Tr0?0a=u5>>(1_Yk&M%vQX7L;4-()$T>5EA{!5vo(N@cpi&a?aAPR^D&p8BYEEpFX8-~ud)%
0qSnx&3PCEFWv!a*KFXG0Dw6%Oz%lALZ)@o%hotP|CrF8CEO2%uQ<%o{0L6aM$`zbvM4j!6bM1nl2Olg%HV!$B<8
sAxfBl1nQz_fT2wAo7P%My%C4BSsu6N%ne4~<w9PEU5g7bh5fN>sk!O}CAc|4!DA1mBaV$qP*Nc_qhwp)!UCr3Zq
44qf4XDm4S1^bwg4D{>6pK^-@=f!UJ>g9ndV6OJ>*)d5F?ppvr5d`2oJr7nxfM=vxzfGGsdxdHYpZmd9#_?!FU&H
B6({_c4#og0*{;fJK`mtio_Yiha%tpL?L;Cpl|Nppvxc
"""


def sqrt_fraction_iv(value, digits=22):
    """Return a certified outward rational enclosure of ``sqrt(value)``."""

    assert value >= 0
    scale = 10**digits
    radicand = value.numerator * scale * scale // value.denominator
    lower_integer = isqrt(radicand)
    lower = F(lower_integer, scale)
    upper = F(lower_integer + 1, scale)
    assert lower * lower <= value <= upper * upper
    return Q.IV(lower, upper)


def cosine_interval(slo, shi):
    """Enclose ``sqrt(1-s^2)`` for every ``s`` in ``[slo,shi]``."""

    assert -F(1, 20) <= slo <= shi <= F(1, 20)
    maximum_abs = max(abs(slo), abs(shi))
    minimum_abs = F(0) if slo <= 0 <= shi else min(abs(slo), abs(shi))
    lower = sqrt_fraction_iv(1 - maximum_abs * maximum_abs)
    upper = sqrt_fraction_iv(1 - minimum_abs * minimum_abs)
    return Q.IV(lower.lo, upper.hi)


def install_q1_interval(slo, shi):
    """Install a frame box containing every Q1 frame on one cover piece."""

    s_iv = Q.IV(slo, shi)
    c_iv = cosine_interval(slo, shi)
    assert c_iv.lo > 0
    Q.FRAMES[1] = ((c_iv, s_iv), (-s_iv, c_iv))

    # Every wall/depth row involving Q1 must be rebuilt with this frame box.
    Q.ROWS.clear()
    Q.wall_and_depth_rows()

    # The dimer midpoint is rho-deep, hence interior.  Its strict projection
    # order fixes the sign of every SAT axis uniformly on the interval.  The
    # called routine asserts that no such sign interval contains zero.
    Q.PAIR_AXES.clear()
    Q.PAIR_AXES.update(
        {
            (1, 2): Q.signed_pair_axes(1, 2),
            (1, 10): Q.signed_pair_axes(1, 10),
        }
    )


def local_rows(branch):
    rows = dict(Q.ROWS)
    rows["sep12"] = Q.separation_row(1, 2, branch[0])
    rows["sep110"] = Q.separation_row(1, 10, branch[1])
    return rows


def decode_certificates():
    compressed = base64.b85decode("".join(CERTIFICATE_DATA.split()))
    raw = zlib.decompress(compressed)
    assert hashlib.sha256(raw).hexdigest() == CERTIFICATE_SHA256
    row_names, records = json.loads(raw)
    assert row_names == sorted(set(row_names))
    assert len(row_names) == 17
    assert all(type(name) is str for name in row_names)
    assert len(records) == CERTIFICATE_COUNT

    certificates = []
    weight_count = 0
    for record in records:
        certificate = {}
        previous_index = -1
        for row_index, weight in record:
            assert type(row_index) is int
            assert previous_index < row_index < len(row_names)
            assert type(weight) is int and weight > 0
            previous_index = row_index
            certificate[row_names[row_index]] = F(weight)
            weight_count += 1
        assert certificate
        certificates.append(certificate)
    assert weight_count == CERTIFICATE_WEIGHT_COUNT
    return certificates


def verify_certificate(branch, certificate):
    rows = local_rows(branch)
    constant = Q.IV(0)
    coefficients = tuple(Q.IV(0) for _ in Q.VARIABLES)
    total_weight = F(0)
    for name, weight in certificate.items():
        assert name in rows and weight > 0
        row = rows[name]
        total_weight += weight
        constant += weight * row.constant
        coefficients = Q.add_vectors(
            coefficients, Q.scale_vector(weight, row.coefficients)
        )

    # Each actual coefficient lies in its computed interval.  Since every
    # variable lies in [0,upper], this is an exact conservative upper bound on
    # the uncancelled affine term, with no appeal to floating-point equality.
    residual = sum(
        max(F(0), coefficient.hi) * upper
        for coefficient, upper in zip(coefficients, Q.UPPER_BOUNDS)
    )
    weighted_upper = constant.hi + residual
    assert weighted_upper < 0, (branch, weighted_upper, residual)
    return weighted_upper / total_weight, residual


def decimal_string(value, places=15):
    return Q.decimal_string(value, places)


def main():
    certificates = decode_certificates()
    endpoints = [
        F(-1, 20) + F(index, 10 * PIECES)
        for index in range(PIECES + 1)
    ]
    assert endpoints[0] == -F(1, 20)
    assert endpoints[-1] == F(1, 20)
    assert all(
        right - left == F(1, 200)
        for left, right in zip(endpoints, endpoints[1:])
    )

    results = []
    certificate_index = 0
    for interval_index, (slo, shi) in enumerate(zip(endpoints, endpoints[1:])):
        install_q1_interval(slo, shi)
        interval_results = []
        for left in range(4):
            for right in range(4):
                branch = (left, right)
                margin, residual = verify_certificate(
                    branch, certificates[certificate_index]
                )
                certificate_index += 1
                interval_results.append((margin, branch, residual))
                results.append((margin, interval_index, branch, residual))

        weakest_margin, weakest_branch, _ = max(interval_results)
        print(
            f"piece {interval_index:02d} "
            f"[{decimal_string(slo, 3)},{decimal_string(shi, 3)}]: "
            f"weakest branch {weakest_branch}, "
            f"uniform-margin upper {decimal_string(weakest_margin)}"
        )

    assert certificate_index == CERTIFICATE_COUNT
    weakest_margin, weakest_interval, weakest_branch, weakest_residual = max(results)
    assert weakest_margin < -F(1, 500)
    print(
        f"global weakest: piece {weakest_interval}, branch {weakest_branch}, "
        f"uniform-margin upper {decimal_string(weakest_margin)}"
    )
    print(f"exact weakest margin: {weakest_margin}")
    print(f"exact weakest residual correction: {weakest_residual}")
    print("all 320 low-sector fixed-frame branches certified infeasible")


if __name__ == "__main__":
    main()
