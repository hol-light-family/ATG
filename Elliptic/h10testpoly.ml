(* ========================================================================= *)
(* The constraints of the finite tests of the H10(Q) preprint as polynomial  *)
(* equations: the definitions.                                               *)
(*                                                                           *)
(* The OpenAI preprint "Hilbert's tenth problem over the rational numbers"   *)
(* (2026) reduces H10 over Z to finite tests, which are lists of rational    *)
(* constraints in the language of h10reduction.ml. This file defines the     *)
(* polynomials with integer coefficients (zterms, of h10nonstd.ml) that      *)
(* express the constraints; the equation p = 0 is represented by the         *)
(* zterm p.                                                                  *)
(*                                                                           *)
(* - Combinators: p = 0 /\ q = 0 is p^2 + q^2 = 0 (zand and, for a family   *)
(*   of equations, zallr: both of H10/zterm.ml), disjunctions are products   *)
(*   (zany), and p <> 0 is p z = 1 for an auxiliary z (znz). Elements of     *)
(*   Q(sqrt 2) are pairs of polynomials (zfadd, zfmul, ...), with the junk   *)
(*   value 0 of a division by 0 (zfdiv).                                     *)
(* - Auxiliary variables come from injective naming functions with           *)
(*   disjoint blocks (zrv, zfvar, zsb).                                      *)
(* - The templates:                                                          *)
(*   - the group law, with ec_add's five cases (zgadd);                      *)
(*   - m E(F), through a chain of additions (zmult);                         *)
(*   - Phi (zphi) and the representation axiom (zrepv);                      *)
(*   - the truncated formal logarithm (zflog), whose coefficients are        *)
(*     unknowns fixed by w = t^3 + b t w^2, (1 - 2 b t w) d = 1 and          *)
(*     n c_n = d_(n-1);                                                      *)
(*   - the local tests (ztests).                                             *)
(* - The polynomials of the constraints (h10_qpt, h10_qadd, h10_qone,        *)
(*   h10_zren, h10_qrepa, h10_qrepb).                                        *)
(* - A lemma: the value of a zterm depends only on its variables             *)
(*   (ZVAL_AGREE).                                                           *)
(* ========================================================================= *)
(* Pruned for this repository: 63 of the 301 theorems of this file are kept. *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/h10reduction.ml";;
needs "H10/zterm.ml";;
needs "Elliptic/arithlib.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_h10testpoly_iface = !the_interface;;
let ellport_h10testpoly_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Definitions: combinators, Q(sqrt 2) pairs, templates, constraints.        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Polynomial combinators. The equation p = 0 is represented by the zterm p, *)
(* p = 0 /\ q = 0 by p^2 + q^2 = 0, and p = 0 \/ q = 0 by p q = 0.           *)
(* ------------------------------------------------------------------------- *)

let zneg = new_definition
 `zneg p = ZMul (ZConst(-- &1)) p`;;

let zsub = new_definition
 `zsub p q = ZAdd p (zneg q)`;;

let zall = define
 `(zall [] = ZConst(&0)) /\
  (zall (CONS p ps) = zand p (zall ps))`;;

let zany = define
 `(zany [] = ZConst(&1)) /\
  (zany (CONS p ps) = ZMul p (zany ps))`;;

let zexp = define
 `(zexp p 0 = ZConst(&1)) /\
  (zexp p (SUC n) = ZMul p (zexp p n))`;;

(* p <> 0, with the auxiliary variable k standing for 1 / p.                 *)

let znz = new_definition
 `znz p k = zsub (ZMul p (ZVar k)) (ZConst(&1))`;;

(* p = r for a rational constant r = n / d.                                  *)

let zratpair = new_definition
 `zratpair (r:real) =
        @nd:int#int. ~(SND nd = &0) /\
                     r = real_of_int(FST nd) / real_of_int(SND nd)`;;

let zeqrat = new_definition
 `zeqrat p r =
        zsub (ZMul (ZConst(SND(zratpair r))) p) (ZConst(FST(zratpair r)))`;;

(* ------------------------------------------------------------------------- *)
(* Auxiliary variables. A template gets an injective naming function nm and *)
(* uses: the Q(sqrt 2)-variables zfvar nm j (two names each), the rational  *)
(* variables ZVar(zrv nm j), and sub-templates with names zsb nm k. The     *)
(* names of its inputs are disjoint from the range of nm.                   *)
(* ------------------------------------------------------------------------- *)

let zrv = new_definition
 `zrv (nm:num->num) j = nm(NPAIR 2 j)`;;

let zsb = new_definition
 `zsb (nm:num->num) k = \j. nm(NPAIR (k + 3) j)`;;

(* ------------------------------------------------------------------------- *)
(* Elements of Q(sqrt 2) as pairs of polynomials (x0 + x1 sqrt 2).          *)
(* ------------------------------------------------------------------------- *)

let zfvar = new_definition
 `zfvar (nm:num->num) j = (ZVar(nm(NPAIR 0 j)),ZVar(nm(NPAIR 1 j)))`;;

let zfc = new_definition
 `zfc (c0:int) (c1:int) = (ZConst c0,ZConst c1)`;;

let zfadd = new_definition
 `zfadd (p0,p1) (q0,q1) = (ZAdd p0 q0,ZAdd p1 q1)`;;

let zfneg = new_definition
 `zfneg (p0,p1) = (zneg p0,zneg p1)`;;

let zfsub = new_definition
 `zfsub p q = zfadd p (zfneg q)`;;

let zfmul = new_definition
 `zfmul (p0,p1) (q0,q1) =
        (ZAdd (ZMul p0 q0) (ZMul (ZConst(&2)) (ZMul p1 q1)),
         ZAdd (ZMul p0 q1) (ZMul p1 q0))`;;

let zfconj = new_definition
 `zfconj (p0:zterm,p1) = (p0,zneg p1)`;;

let zfeq = new_definition
 `zfeq (p0,p1) (q0,q1) = zand (zsub p0 q0) (zsub p1 q1)`;;

let zfeqrat = new_definition
 `zfeqrat (p0,p1) (r0,r1) = zand (zeqrat p0 r0) (zeqrat p1 r1)`;;

(* x <> 0, through its norm x0^2 - 2 x1^2, with k standing for 1 / norm.    *)

let zfnz = new_definition
 `zfnz (p0,p1) k =
        znz (zsub (ZMul p0 p0) (ZMul (ZConst(&2)) (ZMul p1 p1))) k`;;

(* l = ring_div sqrt2_field n d, which is 0 when d = 0.                     *)

let zfdiv = new_definition
 `zfdiv l n d k =
        ZMul (zand (zfnz d k) (zfeq (zfmul l d) n))
             (zand (zfeq d (zfc (&0) (&0))) (zfeq l (zfc (&0) (&0))))`;;

let zfsum = define
 `(zfsum (f:num->zterm#zterm) 0 = zfc (&0) (&0)) /\
  (zfsum f (SUC n) = zfadd (zfsum f n) (f n))`;;

let zfpow = define
 `(zfpow t 0 = zfc (&1) (&0)) /\
  (zfpow t (SUC n) = zfmul t (zfpow t n))`;;

(* ------------------------------------------------------------------------- *)
(* Points of E(Q(sqrt 2)): a triple (v,x,y) is O if v = 0, else (x,y).      *)
(* ------------------------------------------------------------------------- *)

let zptconj = new_definition
 `zptconj ((v,x,y):zterm#(zterm#zterm)#(zterm#zterm)) =
        (v,zfconj x,zfconj y)`;;

(* The group law of E: y^2 = x^3 + b x, b = -11243 + 7950 sqrt 2, as       *)
(* ec_add defines it, junk values included: the five cases O + Q, P + O,   *)
(* P + (-P), doubling and the chord, with the slope zfvar nm 0.            *)

let zgadd = new_definition
 `zgadd nm (v1,x1,y1) (v2,x2,y2) (v3,x3,y3) =
        zany
         [zand v1 (ZMul (zand v3 v2)
                        (zall [znz v3 (zrv nm 2); znz v2 (zrv nm 1);
                               zfeq x3 x2; zfeq y3 y2]));
          zall [znz v1 (zrv nm 0); v2; znz v3 (zrv nm 2);
                zfeq x3 x1; zfeq y3 y1];
          zall [znz v1 (zrv nm 0); znz v2 (zrv nm 1); zfeq x1 x2;
                zfeq (zfadd y1 y2) (zfc (&0) (&0)); v3];
          zall [znz v1 (zrv nm 0); znz v2 (zrv nm 1); zfeq x1 x2;
                zfnz (zfadd y1 y2) (zrv nm 4);
                zfdiv (zfvar nm 0)
                      (zfadd (zfmul (zfc (&3) (&0)) (zfmul x1 x1))
                             (zfc (-- &11243) (&7950)))
                      (zfmul (zfc (&2) (&0)) y1) (zrv nm 5);
                znz v3 (zrv nm 2);
                zfeq x3 (zfsub (zfmul (zfvar nm 0) (zfvar nm 0))
                               (zfadd x1 x2));
                zfeq y3 (zfneg (zfadd (zfmul (zfvar nm 0) x3)
                                      (zfsub y1 (zfmul (zfvar nm 0) x1))))];
          zall [znz v1 (zrv nm 0); znz v2 (zrv nm 1);
                zfnz (zfsub x1 x2) (zrv nm 3);
                zfeq (zfmul (zfvar nm 0) (zfsub x2 x1)) (zfsub y2 y1);
                znz v3 (zrv nm 2);
                zfeq x3 (zfsub (zfmul (zfvar nm 0) (zfvar nm 0))
                               (zfadd x1 x2));
                zfeq y3 (zfneg (zfadd (zfmul (zfvar nm 0) x3)
                                      (zfsub y1 (zfmul (zfvar nm 0) x1))))]]`;;

(* SOME(x,y) is a point of ec_group h10q_curve: on the curve, nonsingular.  *)

let zcurvept = new_definition
 `zcurvept nm x y =
        zand (zfeq (zfmul y y)
                   (zfadd (zfmul x (zfmul x x))
                          (zfmul (zfc (-- &11243) (&7950)) x)))
             (ZMul (zfnz (zfmul (zfc (&2) (&0)) y) (zrv nm 0))
                   (zfnz (zfadd (zfmul (zfc (&3) (&0)) (zfmul x x))
                                (zfc (-- &11243) (&7950))) (zrv nm 1)))`;;

(* SOME(x,y) IN m E(F): a point Q = P_1 and P_(k+1) = Q + P_k with P_m =    *)
(* SOME(x,y); P_1 = (1, zfvar nm 0, zfvar nm 1), and for k >= 2 the point   *)
(* P_k is (ZVar(zrv nm k), zfvar nm (2 k), zfvar nm (2 k + 1)).             *)

let zmpt = new_definition
 `zmpt (nm:num->num) k =
        if k = 1 then (ZConst(&1),zfvar nm 0,zfvar nm 1)
        else (ZVar(zrv nm k),zfvar nm (2 * k),zfvar nm (2 * k + 1))`;;

let zmsteps = define
 `(zmsteps nm 0 = []) /\
  (zmsteps nm (SUC k) =
     CONS (zgadd (zsb nm (SUC k)) (zmpt nm 1) (zmpt nm (SUC k))
                 (zmpt nm (SUC k + 1)))
          (zmsteps nm k))`;;

let zmult = new_definition
 `zmult nm m x y =
        if m = 0 then ZConst(&1)
        else zall (CONS (zcurvept (zsb nm 0) (zfvar nm 0) (zfvar nm 1))
                   (CONS (zall [znz (FST(zmpt nm m)) (zrv nm 0);
                                zfeq (FST(SND(zmpt nm m))) x;
                                zfeq (SND(SND(zmpt nm m))) y])
                         (zmsteps nm (m - 1))))`;;

(* ------------------------------------------------------------------------- *)
(* The language of the tests: codes of ground terms, the names of atoms     *)
(* (h10_avar) and of the auxiliary variables of instance i (h10_xvar i),    *)
(* and the polynomial of the value of a term.                               *)
(* ------------------------------------------------------------------------- *)

let h10_s1code = define
 `(h10_s1code (SyU n) = NPAIR 0 n) /\
  (h10_s1code SyV = NPAIR 1 0) /\
  (h10_s1code (SyR n) = NPAIR 2 n) /\
  (h10_s1code (SyB n) = NPAIR 3 n) /\
  (h10_s1code (SyW n) = NPAIR 4 n) /\
  (h10_s1code (SyH n bt) = NPAIR 5 (NPAIR n (if bt then 1 else 0))) /\
  (h10_s1code (SyJ n bt) = NPAIR 6 (NPAIR n (if bt then 1 else 0)))`;;

let h10_s2code = define
 `h10_s2code (SyX nu bt k w) =
        NPAIR nu (NPAIR (if bt then 1 else 0) (NPAIR k w))`;;

let h10_gtcode = define
 `(h10_gtcode (HConst j) = NPAIR 0 j) /\
  (h10_gtcode HZero = NPAIR 1 0) /\
  (h10_gtcode HOne = NPAIR 2 0) /\
  (h10_gtcode (HAdd t u) = NPAIR 3 (NPAIR (h10_gtcode t) (h10_gtcode u))) /\
  (h10_gtcode (HNeg t) = NPAIR 4 (h10_gtcode t)) /\
  (h10_gtcode (HMul t u) = NPAIR 5 (NPAIR (h10_gtcode t) (h10_gtcode u))) /\
  (h10_gtcode (HCoord j t) = NPAIR 6 (NPAIR j (h10_gtcode t))) /\
  (h10_gtcode (HSk1 K z t) =
     NPAIR 7 (NPAIR K (NPAIR (h10_s1code z) (h10_gtcode t)))) /\
  (h10_gtcode (HSk2 K z2 t u) =
     NPAIR 8 (NPAIR K (NPAIR (h10_s2code z2)
                             (NPAIR (h10_gtcode t) (h10_gtcode u)))))`;;

let h10_avar = new_definition
 `h10_avar t = NPAIR 0 (h10_gtcode t)`;;

let h10_xvar = new_definition
 `h10_xvar i = \j. NPAIR 1 (NPAIR i j)`;;

(* The polynomial of the value of a term, and the variables of the         *)
(* coordinates of T_t.                                                     *)

let h10_tvp = define
 `(h10_tvp (HConst j) = ZVar(h10_avar(HConst j))) /\
  (h10_tvp HZero = ZConst(&0)) /\
  (h10_tvp HOne = ZConst(&1)) /\
  (h10_tvp (HAdd t u) = ZAdd (h10_tvp t) (h10_tvp u)) /\
  (h10_tvp (HNeg t) = zneg (h10_tvp t)) /\
  (h10_tvp (HMul t u) = ZMul (h10_tvp t) (h10_tvp u)) /\
  (h10_tvp (HCoord j t) = ZVar(h10_avar(HCoord j t))) /\
  (h10_tvp (HSk1 K z t) = ZVar(h10_avar(HSk1 K z t))) /\
  (h10_tvp (HSk2 K z2 t u) = ZVar(h10_avar(HSk2 K z2 t u)))`;;

let h10_cvar = new_definition
 `h10_cvar j t = ZVar(h10_avar(HCoord j t))`;;

(* The point T_t: its coordinates zfvar nm 0 = (x0 + x1 sqrt 2) / x2 and    *)
(* zfvar nm 1 = (y0 + y1 sqrt 2) / y2, with the junk value 0 if x2 or y2 is *)
(* 0.                                                                       *)

let zptd = new_definition
 `zptd nm t =
        zand (zfdiv (zfvar nm 0) (h10_cvar 0 t,h10_cvar 1 t)
                    (h10_cvar 2 t,ZConst(&0)) (zrv nm 0))
             (zfdiv (zfvar nm 1) (h10_cvar 3 t,h10_cvar 4 t)
                    (h10_cvar 5 t,ZConst(&0)) (zrv nm 1))`;;

let zptv = new_definition
 `zptv nm t = (h10_tvp t,zfvar nm 0,zfvar nm 1)`;;

(* ------------------------------------------------------------------------- *)
(* The polynomials of the constraints.                                       *)
(* ------------------------------------------------------------------------- *)

(* The point axiom (2.2) for t: t = 0, or x2, y2 <> 0, T_t in m E(F) and    *)
(* x y <> 0.                                                                 *)

let h10_qpt = new_definition
 `h10_qpt m nm t =
        ZMul (h10_tvp t)
             (zall [znz (h10_cvar 2 t) (zrv nm 0);
                    znz (h10_cvar 5 t) (zrv nm 1);
                    zptd (zsb nm 0) t;
                    zmult (zsb nm 1) m (zfvar (zsb nm 0) 0)
                          (zfvar (zsb nm 0) 1);
                    zfnz (zfvar (zsb nm 0) 0) (zrv nm 2);
                    zfnz (zfvar (zsb nm 0) 1) (zrv nm 3)])`;;

(* Additivity T_(t+u) = T_t + T_u.                                           *)

let h10_qadd = new_definition
 `h10_qadd nm t u =
        zall [zptd (zsb nm 0) t; zptd (zsb nm 1) u;
              zptd (zsb nm 2) (HAdd t u);
              zgadd (zsb nm 3) (zptv (zsb nm 0) t) (zptv (zsb nm 1) u)
                    (zptv (zsb nm 2) (HAdd t u))]`;;

(* T_1 = P0.                                                                 *)

let h10_qone = define
 `(h10_qone nm NONE = ZConst(&1)) /\
  (h10_qone nm (SOME(px,py)) =
        zall [zptd (zsb nm 0) HOne;
              zfeqrat (zfvar (zsb nm 0) 0) px;
              zfeqrat (zfvar (zsb nm 0) 1) py])`;;

(* The root equation f(a) = 0.                                               *)

let h10_zren = define
 `(h10_zren (ZVar j) = ZVar(h10_avar(HConst j))) /\
  (h10_zren (ZConst c) = ZConst c) /\
  (h10_zren (ZAdd s t) = ZAdd (h10_zren s) (h10_zren t)) /\
  (h10_zren (ZMul s t) = ZMul (h10_zren s) (h10_zren t))`;;

(* Phi(b): b = 0, or the variables m, md, t, e, x1, y1, z1, x2, y2, z2, U   *)
(* = ZVar(zrv nm 0), ..., ZVar(zrv nm 10) satisfy its conditions; zrv nm    *)
(* 11, ..., 14 are inverses.                                                *)

let h10_nzints = define
 `(h10_nzints 0 = []) /\
  (h10_nzints (SUC n) =
     CONS (&(SUC n):int) (CONS (--(&(SUC n))) (h10_nzints n)))`;;

(* The parts 1 + md b t^2 and e H, H = m b (m b - U^2), of Phi.            *)

let zphiden = new_definition
 `zphiden nm b =
        ZAdd (ZConst(&1))
             (ZMul (ZVar(zrv nm 1)) (ZMul b (ZMul (ZVar(zrv nm 2))
                                                  (ZVar(zrv nm 2)))))`;;

let zphieh = new_definition
 `zphieh nm b =
        ZMul (ZVar(zrv nm 3))
             (ZMul (ZMul (ZVar(zrv nm 0)) b)
                   (zsub (ZMul (ZVar(zrv nm 0)) b)
                         (ZMul (ZVar(zrv nm 10)) (ZVar(zrv nm 10)))))`;;

(* y^2 = x (x - c) (x + 3 c) and x = m b z^2.                              *)

let zphicurve = new_definition
 `zphicurve y x c =
        zsub (ZMul y y)
             (ZMul x (ZMul (zsub x c) (ZAdd x (ZMul (ZConst(&3)) c))))`;;

let zphisq = new_definition
 `zphisq nm b x z = zsub x (ZMul (ZMul (ZVar(zrv nm 0)) b) (ZMul z z))`;;

let zphi = new_definition
 `zphi nm b =
   ZMul b
    (zall
      [zany (MAP (\c. zsub (ZVar(zrv nm 0)) (ZConst c)) (h10_nzints 144));
       zany (MAP (\c. zsub (ZVar(zrv nm 1)) (ZConst c))
                 (h10_nzints (4 * 223092870 EXP 2)));
       znz (zphiden nm b) (zrv nm 11);
       zsub (ZMul (ZVar(zrv nm 10)) (zphiden nm b))
            (ZMul b (zsub (ZConst(&1))
                          (ZMul (ZVar(zrv nm 1))
                                (ZMul b (ZMul (ZVar(zrv nm 2))
                                              (ZVar(zrv nm 2)))))));
       znz (zphieh nm b) (zrv nm 12);
       zphicurve (ZVar(zrv nm 5)) (ZVar(zrv nm 4)) (ZVar(zrv nm 3));
       zphisq nm b (ZVar(zrv nm 4)) (ZVar(zrv nm 6));
       znz (ZVar(zrv nm 6)) (zrv nm 13);
       zphicurve (ZVar(zrv nm 8)) (ZVar(zrv nm 7)) (zphieh nm b);
       zphisq nm b (ZVar(zrv nm 7)) (ZVar(zrv nm 9));
       znz (ZVar(zrv nm 9)) (zrv nm 14)])`;;

(* The representation axiom on the polynomials A and W z of the value of A  *)
(* and of its Skolem symbols at precision K.                                *)

let zcform = new_definition
 `zcform (alpha:num->int) (gam:num->int) b u v =
        if b = 4 then v
        else ZAdd (ZMul (ZConst(alpha b)) u) (ZMul (ZConst(gam b)) v)`;;

let zslope = new_definition
 `zslope A (W:h10sym1->zterm) j =
        if j = 0 then W(SyU 0) else if j = 1 then W(SyU 1)
        else zsub (zsub (ZMul A (W SyV)) (W(SyU 0))) (W(SyU 1))`;;

let zmember = new_definition
 `zmember alpha gam A (W:h10sym1->zterm) nu =
        if nu = 0 then W SyV
        else zcform alpha gam ((nu - 1) DIV 3)
                    (zslope A W ((nu - 1) MOD 3)) (W SyV)`;;

let zekl = new_definition
 `zekl (Kset:num->bool) =
        APPEND (MAP (\k. &k:int) (list_of_set Kset))
               (MAP (\k. --(&k:int)) (list_of_set Kset))`;;

let zrepnu = new_definition
 `zrepnu alpha gam Kset nm A (W:h10sym1->zterm) nu =
        zall [znz (W(SyR nu)) (zrv nm (NPAIR nu 1));
              zsub (zsub (ZMul (W(SyB nu)) (W(SyB nu))) (ZConst(&2)))
                   (ZMul (W(SyR nu)) (W(SyW nu)));
              zany (MAP (\ek. zsub (zmember alpha gam A W nu)
                                   (ZMul (ZConst ek) (W(SyR nu))))
                        (zekl Kset));
              znz (W(SyH nu T)) (zrv nm (NPAIR nu 2));
              znz (W(SyH nu F)) (zrv nm (NPAIR nu 3));
              znz (W(SyJ nu T)) (zrv nm (NPAIR nu 4));
              znz (W(SyJ nu F)) (zrv nm (NPAIR nu 5))]`;;

let zrepv = new_definition
 `zrepv alpha gam Kset nm A (W:h10sym1->zterm) =
        zall (CONS (znz (W SyV) (zrv nm 0))
                   (MAP (zrepnu alpha gam Kset nm A W)
                        (list_of_seq (\i. i) 13)))`;;

let h10_qrepa = new_definition
 `h10_qrepa alpha gam Kset nm K A =
        zrepv alpha gam Kset nm (h10_tvp A)
              (\z. ZVar(h10_avar(HSk1 K z A)))`;;

(* The local tests (2.15), (2.16). A certified membership D in r^l (R_F)_p *)
(* with the certificate wit 0, ..., wit 5, the formal points, the          *)
(* t-coordinate (nf_ec_tcoord) and the truncated formal logarithm l_K of   *)
(* E.                                                                      *)

let zinloc = new_definition
 `zinloc r B (sg:int) l (wit:num->zterm) D =
        zand (zfeq (zfmul D (wit 2,wit 3))
                   (zfmul (zexp r l,ZConst(&0)) (wit 0,wit 1)))
             (zsub (zsub (ZMul (ZAdd (wit 2) (ZMul (ZMul (ZConst sg) B)
                                                    (wit 3)))
                               (wit 4))
                         (ZConst(&1)))
                   (ZMul r (wit 5)))`;;

let zformal = new_definition
 `zformal nm r B sg wit ((v,x,y):zterm#(zterm#zterm)#(zterm#zterm)) =
        ZMul v (zall [zfnz x (zrv nm 0);
                      zfeq (zfmul (zfvar nm 0) x) (zfc (&1) (&0));
                      zinloc r B sg 1 wit (zfvar nm 0)])`;;

let ztcoord = new_definition
 `ztcoord nm ((v,x,y):zterm#(zterm#zterm)#(zterm#zterm)) t =
        ZMul (zand v (zfeq t (zfc (&0) (&0))))
             (zand (znz v (zrv nm 0)) (zfdiv t x y (zrv nm 1)))`;;

(* l = l_K(t): the coefficients w_n, d_n (n <= K) of w(t) and of the        *)
(* invariant differential, and c_n (1 <= n <= K) of the logarithm, as the  *)
(* variables zfvar nm (NPAIR 0 n), zfvar nm (NPAIR 1 n), zfvar nm (NPAIR 2 *)
(* n), determined by w = t^3 + b t w^2, (1 - 2 b t w) d = 1 and n c_n =     *)
(* d_(n-1).                                                                  *)

let zflog = new_definition
 `zflog nm K t l =
   zand
    (zallr (\n.
       zand (zfeq (zfvar nm (NPAIR 0 n))
                  (if n = 0 then zfc (&0) (&0)
                   else zfadd (if n = 3 then zfc (&1) (&0) else zfc (&0) (&0))
                              (zfmul (zfc (-- &11243) (&7950))
                                (zfsum (\i. zfmul (zfvar nm (NPAIR 0 i))
                                                 (zfvar nm
                                                    (NPAIR 0 (n - 1 - i))))
                                       n))))
            (zfeq (zfvar nm (NPAIR 1 n))
                  (if n = 0 then zfc (&1) (&0)
                   else zfmul (zfc (-- &22486) (&15900))
                          (zfsum (\i. zfmul (zfvar nm (NPAIR 0 i))
                                            (zfvar nm (NPAIR 1 (n - 1 - i))))
                                 n))))
       (K + 1))
    (zand (zallr (\n. zfeq (zfmul (zfc (&(n + 1)) (&0))
                                  (zfvar nm (NPAIR 2 (n + 1))))
                           (zfvar nm (NPAIR 1 n))) K)
          (zfeq l (zfsum (\n. zfmul (zfvar nm (NPAIR 2 (n + 1)))
                                    (zfpow t (n + 1))) K)))`;;

(* The tests at one contact value and branch, for the points of the terms  *)
(* h, h y, j0 and (h - 4) y and the value a of y.                          *)

let ztests = new_definition
 `ztests nm K r B sg (wit:num->num->zterm) h hy j0 h4y a =
    zall [zptd (zsb nm 0) h; zptd (zsb nm 1) hy; zptd (zsb nm 2) j0;
          zptd (zsb nm 3) h4y;
          zformal (zsb nm 4) r B sg (wit 0) (zptv (zsb nm 1) hy);
          ztcoord (zsb nm 5) (zptv (zsb nm 0) h) (zfvar nm 0);
          zflog (zsb nm 6) K (zfvar nm 0) (zfvar nm 1);
          zfnz (zfvar nm 1) (zrv nm 0);
          ztcoord (zsb nm 7) (zptv (zsb nm 1) hy) (zfvar nm 2);
          zflog (zsb nm 8) K (zfvar nm 2) (zfvar nm 3);
          zfeq (zfmul (zfvar nm 4) (zfvar nm 1)) (zfvar nm 3);
          zinloc r B sg K (wit 1) (zfsub (zfvar nm 4) (a,ZConst(&0)));
          zformal (zsb nm 9) r B sg (wit 2) (zptconj (zptv (zsb nm 2) j0));
          zformal (zsb nm 10) r B sg (wit 3)
                  (zptconj (zptv (zsb nm 3) h4y));
          ztcoord (zsb nm 11) (zptconj (zptv (zsb nm 3) h4y)) (zfvar nm 5);
          ztcoord (zsb nm 12) (zptconj (zptv (zsb nm 2) j0)) (zfvar nm 6);
          zfdiv (zfvar nm 7) (zfvar nm 5) (zfvar nm 6) (zrv nm 1);
          zinloc r B sg K (wit 4) (zfvar nm 7)]`;;

let h10_qtest = new_definition
 `h10_qtest nm K nu bt A y =
        ztests nm K (ZVar(h10_avar(HSk1 K (SyR nu) A)))
               (ZVar(h10_avar(HSk1 K (SyB nu) A)))
               (if bt then &1 else -- &1)
               (\k w. ZVar(h10_avar(HSk2 K (SyX nu bt k w) A y)))
               (HSk1 K (SyH nu bt) A)
               (HMul (HSk1 K (SyH nu bt) A) y)
               (HSk1 K (SyJ nu bt) A)
               (HMul (HAdd (HSk1 K (SyH nu bt) A) (HNeg (h10_num 4))) y)
               (h10_tvp y)`;;

let h10_qrepb = new_definition
 `h10_qrepb nm K A y =
        zall (MAP (\nu. zand (h10_qtest (zsb nm (2 * nu)) K nu T A y)
                             (h10_qtest (zsb nm (2 * nu + 1)) K nu F A y))
                  (list_of_seq (\i. i) 13))`;;

(* ------------------------------------------------------------------------- *)
(* Generic lemmas: combinators.                                              *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The value of a zterm depends only on its variables.                       *)
(* ------------------------------------------------------------------------- *)

let ZVAL_AGREE = prove
 (`!a b p. (!k. k IN zvars p ==> a k = b k) ==> zval_real a p = zval_real b p`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC zterm_INDUCT THEN
  REWRITE_TAC[zval_real; zvars; IN_SING; IN_UNION] THEN
  MESON_TAC[]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_h10testpoly_iface;;
type_invention_error := ellport_h10testpoly_tie;;
