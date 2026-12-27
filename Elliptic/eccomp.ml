(* ========================================================================= *)
(* Substitution and base change on the function field L = F(E) of an         *)
(* elliptic curve E over a field F.                                          *)
(*                                                                           *)
(* For a point (x,y) of E over L whose x-coordinate is transcendental over   *)
(* F, substituting t |-> x and s |-> y gives an endomorphism theta of L over *)
(* F (EC_FSUBST). On E(L) it is a group endomorphism sending the generic     *)
(* point xi to (x,y) (EC_FSUBST_GROUP), and it commutes with the conjugation *)
(* sigma of L over F(t) when (x,y) is odd (EC_FSUBST_CONJ). Under theta the  *)
(* degree height of a rational function is multiplied by the height of x     *)
(* (RATFUN_HEIGHT_SUBST).                                                    *)
(*                                                                           *)
(* Base change along a field monomorphism h: F -> K gives a monomorphism     *)
(* from L to the function field of E_h over K (EC_FBASE).                    *)
(*                                                                           *)
(* The points p with sigma(p) = -p form a subgroup of E(L), on which the     *)
(* height satisfies the parallelogram law (EC_FODD_PARALLELOGRAM) and on     *)
(* which the substitution for an odd point R multiplies heights by the       *)
(* height of R (EC_FODD_SUBST).                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 63 of the 71 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/hasse.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_eccomp_iface = !the_interface;;
let ellport_eccomp_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Type abbreviation for elements of the function field L, removed at the    *)
(* end of the file.                                                          *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* ------------------------------------------------------------------------- *)
(* Evaluation of polynomials over F at an element w of an F[t]-algebra l.    *)
(* ------------------------------------------------------------------------- *)

let ratfun_eval = new_definition
 `ratfun_eval (f:A ring) (l:B ring) (iota:((1->num)->A)->B) p w =
        poly_extend (f,l) (\c. iota(poly_const f c)) (\v:1. w) p`;;

let RATFUN_EVAL_CONST_HOM = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B).
        ring_homomorphism(poly_ring f (:1),l) iota
        ==> ring_homomorphism(f,l) (\c. iota(poly_const f c))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\c. (iota:((1->num)->A)->B)(poly_const f c)) = iota o poly_const f`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM];
    ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE; RING_HOMOMORPHISM_POLY_CONST]]);;

let RATFUN_EVAL_HOM = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) w.
        ring_homomorphism(poly_ring f (:1),l) iota /\ w IN ring_carrier l
        ==> ring_homomorphism(poly_ring f (:1),l)
                             (\p. ratfun_eval f l iota p w)`,
  ASM_SIMP_TAC[ratfun_eval; ETA_AX; RING_HOMOMORPHISM_POLY_EXTEND;
    RATFUN_EVAL_CONST_HOM]);;

let RATFUN_EVAL_IN_CARRIER = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) p w.
        ratfun_eval f l iota p w IN ring_carrier l`,
  REWRITE_TAC[ratfun_eval; POLY_EXTEND]);;

let RATFUN_EVAL_CONST = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) c w.
        ring_homomorphism(poly_ring f (:1),l) iota /\ c IN ring_carrier f
        ==> ratfun_eval f l iota (poly_const f c) w = iota(poly_const f c)`,
  ASM_SMT_TAC[ratfun_eval; POLY_EXTEND_CONST; o_DEF; RING_HOMOMORPHISM_COMPOSE;
    RING_HOMOMORPHISM_POLY_CONST]);;

let RATFUN_EVAL = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) w.
        ring_homomorphism(poly_ring f (:1),l) iota /\ w IN ring_carrier l
        ==> ring_homomorphism(poly_ring f (:1),l)
                             (\p. ratfun_eval f l iota p w) /\
            (!p. ratfun_eval f l iota p w IN ring_carrier l) /\
            (!c. c IN ring_carrier f
                 ==> ratfun_eval f l iota (poly_const f c) w =
                     iota(poly_const f c)) /\
            ratfun_eval f l iota (poly_var f one) w = w /\
            ratfun_eval f l iota (poly_0 f) w = ring_0 l /\
            ratfun_eval f l iota (poly_1 f) w = ring_1 l`,
  ASM_SIMP_TAC[RATFUN_EVAL_CONST_HOM; ratfun_eval; ETA_AX; POLY_EXTEND;
    POLY_EXTEND_CONST; POLY_EXTEND_VAR; POLY_EXTEND_0; POLY_EXTEND_1;
    RING_HOMOMORPHISM_POLY_EXTEND]);;

let RATFUN_EVAL_LINEAR_CUBIC = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) a1 a2 a3 a4 a6 w.
        ring_homomorphism(poly_ring f (:1),l) iota /\ w IN ring_carrier l /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ratfun_eval f l iota (ec_linear(f,a1,a2,a3,a4,a6)) w =
            ring_add l (ring_mul l (iota(poly_const f a1)) w)
                       (iota(poly_const f a3)) /\
            ratfun_eval f l iota (ec_cubic(f,a1,a2,a3,a4,a6)) w =
            ring_add l (ring_pow l w 3)
              (ring_add l (ring_mul l (iota(poly_const f a2))
                                      (ring_pow l w 2))
                (ring_add l (ring_mul l (iota(poly_const f a4)) w)
                            (iota(poly_const f a6))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL(ISPECL [`f:A ring`; `l:B ring`;
    `\p. ratfun_eval f l (iota:((1->num)->A)->B) p w`]
    EC_LINEAR_CUBIC_HOMOMORPHISM)) THEN
  ASM_SIMP_TAC[RATFUN_EVAL]);;

let RATFUN_EVAL_IMAGE = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) th w p.
        ring_homomorphism(poly_ring f (:1),l) iota /\
        ring_homomorphism(l,l) th /\ w IN ring_carrier l /\
        (!c. c IN ring_carrier f
             ==> th(iota(poly_const f c)) = iota(poly_const f c)) /\
        p IN ring_carrier(poly_ring f (:1))
        ==> th(ratfun_eval f l iota p w) = ratfun_eval f l iota p (th w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RATFUN_EVAL_CONST_HOM) THEN
  REWRITE_TAC[ratfun_eval] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `l:B ring`;
                 `\c. (iota:((1->num)->A)->B) (poly_const f c)`; `(:1)`;
                 `\v:1. (w:B)`; `th:B->B`; `p:(1->num)->A`]
    POLY_EXTEND_HOMOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[POLY_EXTEND_EQ; o_THM; RING_HOMOMORPHISM_IN_CARRIER]);;

let RATFUN_EVAL_UNIQUE = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) th p.
        ring_monomorphism(poly_ring f (:1),l) iota /\
        ring_homomorphism(l,l) th /\
        (!c. c IN ring_carrier f
             ==> th(iota(poly_const f c)) = iota(poly_const f c)) /\
        p IN ring_carrier(poly_ring f (:1))
        ==> th(iota p) =
            ratfun_eval f l iota p (th(iota(poly_var f one)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ratfun_eval] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL
   [`f:A ring`; `l:B ring`; `(:1)`;
    `\c. (iota:((1->num)->A)->B)(poly_const f c)`;
    `\v:1. (th:B->B)((iota:((1->num)->A)->B)(poly_var (f:A ring) one))`;
    `(th:B->B) o (iota:((1->num)->A)->B)`; `p:(1->num)->A`]
   POLY_EXTEND_UNIQUE) THEN
  REWRITE_TAC[o_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SMT_TAC[FORALL_ONE_THM; o_DEF; RING_HOMOMORPHISM_COMPOSE;
    RING_HOMOMORPHISM_POLY_CONST]);;

(* ------------------------------------------------------------------------- *)
(* Heights of rational functions under substitution. Write w = c/d and z =   *)
(* a/b in lowest terms with n = max(deg c,deg d) >= 1 and m = max(deg a,deg  *)
(* b). The homogenizations A = d^m a(c/d) and B = d^m b(c/d) are coprime of  *)
(* degree at most m n, with equality for one of them.                        *)
(* ------------------------------------------------------------------------- *)

let RATFUNSUBST_HOMOG = prove
 (`!(r:A ring) (s:B ring) h x y p k.
        ring_homomorphism(r,s) h /\
        x IN ring_carrier s /\ y IN ring_carrier s /\
        p IN ring_carrier(poly_ring r (:1)) /\ poly_deg r p <= k
        ==> ring_mul s (ring_pow s y k) (poly_extend (r,s) h (\v:1. x) p) =
            ring_sum s (0..k)
             (\i. ring_mul s (h(coeff i p))
                    (ring_mul s (ring_pow s (ring_mul s x y) i)
                                (ring_pow s y (k - i))))`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) POLY_EXTEND_UNIVARIATE o
    rand o lhand o snd) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `ring_sum s (0..poly_deg r p)
      (\i. ring_mul s (h (coeff i p)) (ring_pow s x i)) =
    ring_sum s (0..k)
      (\i. ring_mul s ((h:A->B) (coeff i p)) (ring_pow s x i))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUM_SUPERSET THEN
    REWRITE_TAC[SUBSET; IN_NUMSEG] THEN
    ASM_SMT_TAC[COEFF_GT_DEG; RING_HOMOMORPHISM_0; RING_MUL_LZERO; RING_POW];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_POW; FINITE_NUMSEG; RING_MUL;
     RING_HOMOMORPHISM_IN_CARRIER; COEFF_IN_CARRIER_ALT; IN_POLY_RING_UNIV];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[IN_NUMSEG] THEN ASM_SMT_TAC[RING_POW_ADD; RING_MUL_POW; RING_POW;
    RING_HOMOMORPHISM_IN_CARRIER; COEFF_IN_CARRIER_ALT;
    IN_POLY_RING_UNIV; RING_MUL_ASSOC; RING_MUL_SYM]);;

let RATFUNSUBST_SPLIT = prove
 (`!(s:B ring) g y z m.
        (!i. g i IN ring_carrier s) /\ y IN ring_carrier s /\
        z IN ring_carrier s
        ==> ?q. q IN ring_carrier s /\
                ring_sum s (0..m)
                 (\i. ring_mul s (g i)
                        (ring_mul s (ring_pow s z i) (ring_pow s y (m - i)))) =
                ring_add s (ring_mul s (g m) (ring_pow s z m))
                           (ring_mul s y q)`,
  REPLICATE_TAC 4 GEN_TAC THEN INDUCT_TAC THEN STRIP_TAC THENL
   [ASM_SMT_TAC[RING_SUM_CLAUSES_NUMSEG; RING_0; ring_pow; RING_MUL_RZERO;
      RING_ADD_RZERO; RING_MUL_RID; RING_1];
    ALL_TAC] THEN
  EXISTS_TAC
   `ring_sum s (0..m)
     (\i. ring_mul s ((g:num->B) i)
            (ring_mul s (ring_pow s z i) (ring_pow s y (m - i))))` THEN
  ASM_SIMP_TAC[RING_SUM; RING_SUM_CLAUSES_NUMSEG; LE_0; RING_MUL; RING_POW;
    SUB_REFL; ring_pow; RING_MUL_RID] THEN
  SUBGOAL_THEN
   `ring_sum s (0..m)
     (\i. ring_mul s (g i)
            (ring_mul s (ring_pow s z i) (ring_pow s y (SUC m - i)))) =
    ring_mul s y
     (ring_sum s (0..m)
       (\i. ring_mul s ((g:num->B) i)
              (ring_mul s (ring_pow s z i) (ring_pow s y (m - i)))))`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (rand o rand) RING_SUM_LMUL o rand o snd) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG; RING_MUL; RING_POW] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN ASM_SMT_TAC[ring_pow; RING_POW; RING_MUL;
      RING_MUL_ASSOC; RING_MUL_SYM];
    MATCH_MP_TAC RING_ADD_SYM THEN
    ASM_SIMP_TAC[RING_MUL; RING_POW; RING_SUM]]);;

let RATFUNSUBST_COPRIME = prove
 (`!r (a:A) b u v c d e q m n.
        integral_domain r /\ bezout_ring r /\
        ring_coprime r (c,d) /\ ring_unit r e /\
        b IN ring_carrier r /\ u IN ring_carrier r /\ v IN ring_carrier r /\
        q IN ring_carrier r /\
        a = ring_add r (ring_mul r e (ring_pow r c m)) (ring_mul r d q) /\
        ring_add r (ring_mul r a u) (ring_mul r b v) = ring_pow r d n
        ==> ring_coprime r (a,b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(c:A) IN ring_carrier r /\ d IN ring_carrier r /\ e IN ring_carrier r`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_COPRIME_IN_CARRIER; RING_UNIT_IN_CARRIER]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN ring_carrier r` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ring_coprime r (a:A,d)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ring_coprime r (ring_mul r e (ring_pow r c m),d:A)` MP_TAC
    THENL
     [ASM_SMT_TAC[RING_COPRIME_LMUL; RING_POW; RING_COPRIME_UNIT;
       RING_COPRIME_LPOW];
      ALL_TAC] THEN
    REWRITE_TAC[ring_coprime] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `g:A` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `ring_mul r e (ring_pow r c m) = ring_sub r a (ring_mul r d (q:A))`
    SUBST1_TAC THENL
     [UNDISCH_THEN
       `a = ring_add r (ring_mul r e (ring_pow r c m)) (ring_mul r d (q:A))`
       SUBST1_TAC THEN
      SUBGOAL_THEN `ring_pow r (c:A) m IN ring_carrier r` MP_TAC THENL
       [ASM_SIMP_TAC[RING_POW]; ALL_TAC] THEN
      SPEC_TAC(`ring_pow r (c:A) m`,`x:A`) THEN RING_TAC;
      MATCH_MP_TAC RING_DIVIDES_SUB THEN ASM_SIMP_TAC[RING_DIVIDES_RMUL]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ring_coprime r (a:A,ring_pow r d n)` MP_TAC THENL
   [MATCH_MP_TAC RING_COPRIME_RPOW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SMT_TAC[ring_coprime; RING_DIVIDES_ADD; RING_DIVIDES_RMUL]);;

let RATFUNSUBST_POLY_LEAD_SUM = prove
 (`!(f:A ring) n (g:K->(1->num)->A) a k.
        FINITE k /\ (!i. i IN k ==> poly_lead f n (g i) (a i))
        ==> poly_lead f n (ring_sum (poly_ring f (:1)) k g) (ring_sum f k a)`,
  REPLICATE_TAC 4 GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[RING_SUM_CLAUSES; POLY_LEAD_0] THEN
  MAP_EVERY X_GEN_TAC [`j:K`; `t:K->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN ASM_SMT_TAC[RING_SUM_CLAUSES; poly_lead;
    POLY_LEAD_IN_CARRIER; POLY_LEAD_ADD]);;

let RATFUNSUBST_LEAD = prove
 (`!(f:A ring) p c d m n.
        p IN ring_carrier(poly_ring f (:1)) /\
        c IN ring_carrier(poly_ring f (:1)) /\
        d IN ring_carrier(poly_ring f (:1)) /\
        poly_deg f c <= n /\ poly_deg f d <= n
        ==> poly_lead f (m * n)
             (ring_sum (poly_ring f (:1)) (0..m)
               (\i. ring_mul (poly_ring f (:1)) (poly_const f (coeff i p))
                     (ring_mul (poly_ring f (:1))
                       (ring_pow (poly_ring f (:1)) c i)
                       (ring_pow (poly_ring f (:1)) d (m - i)))))
             (ring_sum f (0..m)
               (\i. ring_mul f (coeff i p)
                     (ring_mul f (ring_pow f (coeff n c) i)
                                 (ring_pow f (coeff n d) (m - i)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RATFUNSUBST_POLY_LEAD_SUM THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC POLY_LEAD_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`0 + i * n + (m - i) * n`;
    `ring_mul f (coeff i (p:(1->num)->A))
      (ring_mul f (ring_pow f (coeff n c) i)
                  (ring_pow f (coeff n d) (m - i)))`] THEN
  ASM_SMT_TAC[POLY_LEAD_MUL; POLY_LEAD_CONST; COEFF_IN_CARRIER_ALT;
    IN_POLY_RING_UNIV; POLY_LEAD_POW; POLY_LEAD_EXISTS]);;

let RATFUNSUBST_EVAL_HOMOG = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) w c d p j.
        ring_homomorphism(poly_ring f (:1),l) iota /\
        w IN ring_carrier l /\
        c IN ring_carrier(poly_ring f (:1)) /\
        d IN ring_carrier(poly_ring f (:1)) /\
        ring_mul l w (iota d) = iota c /\
        p IN ring_carrier(poly_ring f (:1)) /\ poly_deg f p <= j
        ==> iota(ring_sum (poly_ring f (:1)) (0..j)
                  (\i. ring_mul (poly_ring f (:1)) (poly_const f (coeff i p))
                        (ring_mul (poly_ring f (:1))
                          (ring_pow (poly_ring f (:1)) c i)
                          (ring_pow (poly_ring f (:1)) d (j - i))))) =
            ring_mul l (ring_pow l (iota d) j) (ratfun_eval f l iota p w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ratfun_eval] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RATFUN_EVAL_CONST_HOM) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`;
                 `\c. (iota:((1->num)->A)->B)(poly_const f c)`; `w:B`;
                 `(iota:((1->num)->A)->B) d`; `p:(1->num)->A`; `j:num`]
    RATFUNSUBST_HOMOG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th -> W(MP_TAC o PART_MATCH (lhand o rand)
   (REWRITE_RULE[IMP_IMP; RIGHT_IMP_FORALL_THM]
      (MATCH_MP RING_HOMOMORPHISM_SUM th)) o lhand o snd)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN
    RING_CARRIER_TAC THEN
    ASM_SIMP_TAC[POLY_CONST; COEFF_IN_CARRIER_ALT;
                 GSYM IN_POLY_RING_UNIV];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC RING_SUM_EQ THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN
   `poly_const f (coeff i (p:(1->num)->A)) IN ring_carrier(poly_ring f (:1))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_CONST; COEFF_IN_CARRIER_ALT; IN_POLY_RING_UNIV];
    ALL_TAC] THEN
  let th = ASSUME
   `ring_homomorphism (poly_ring f (:1),l) (iota:((1->num)->A)->B)` in
  ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_MUL th;
               MATCH_MP RING_HOMOMORPHISM_POW th; RING_MUL; RING_POW]);;

let RATFUNSUBST_PAIR = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) w a b c d.
        field f /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        w IN ring_carrier l /\
        ring_coprime (poly_ring f (:1)) (c,d) /\
        ~(d = ring_0(poly_ring f (:1))) /\
        ring_mul l w (iota d) = iota c /\
        ring_coprime (poly_ring f (:1)) (a,b) /\
        ~(b = ring_0(poly_ring f (:1)))
        ==> ?A B. ring_coprime (poly_ring f (:1)) (A,B) /\
                  MAX (poly_deg f A) (poly_deg f B) =
                  MAX (poly_deg f a) (poly_deg f b) *
                  MAX (poly_deg f c) (poly_deg f d) /\
                  iota A = ring_mul l (ring_pow l (iota d)
                                        (MAX (poly_deg f a) (poly_deg f b)))
                                      (ratfun_eval f l iota a w) /\
                  iota B = ring_mul l (ring_pow l (iota d)
                                        (MAX (poly_deg f a) (poly_deg f b)))
                                      (ratfun_eval f l iota b w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN
   `integral_domain(poly_ring (f:A ring) (:1)) /\
    bezout_ring(poly_ring f (:1)) /\ integral_domain f`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POLY_RING; FIELD_IMP_INTEGRAL_DOMAIN;
                 PID_POLY_RING; PID_IMP_BEZOUT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(a:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (b:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (c:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (d:(1->num)->A) IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_COPRIME_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `a:(1->num)->A`; `b:(1->num)->A`]
    BEZOUT_RING_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:(1->num)->A` (X_CHOOSE_THEN `v:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC
   `m = MAX (poly_deg f (a:(1->num)->A)) (poly_deg f (b:(1->num)->A))` THEN
  ABBREV_TAC
   `n = MAX (poly_deg f (c:(1->num)->A)) (poly_deg f (d:(1->num)->A))` THEN
  ABBREV_TAC
   `k = MAX (poly_deg f (u:(1->num)->A)) (poly_deg f (v:(1->num)->A))` THEN
  SUBGOAL_THEN
   `poly_deg f (a:(1->num)->A) <= m /\ poly_deg f (b:(1->num)->A) <= m /\
    poly_deg f (c:(1->num)->A) <= n /\ poly_deg f (d:(1->num)->A) <= n /\
    poly_deg f (u:(1->num)->A) <= k /\ poly_deg f (v:(1->num)->A) <= k`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "n"; "k"] THEN ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun (p,j,h) ->
    ABBREV_TAC(mk_eq(mk_var(h,`:(1->num)->A`),
      subst [p,`p:(1->num)->A`; j,`j:num`]
       `ring_sum (poly_ring f (:1)) (0..j)
         (\i. ring_mul (poly_ring f (:1))
               (poly_const f (coeff i (p:(1->num)->A)))
               (ring_mul (poly_ring f (:1))
                 (ring_pow (poly_ring f (:1)) c i)
                 (ring_pow (poly_ring f (:1)) d (j - i))))`)))
   [`a:(1->num)->A`,`m:num`,"ah"; `b:(1->num)->A`,`m:num`,"bh";
    `u:(1->num)->A`,`k:num`,"uh"; `v:(1->num)->A`,`k:num`,"vh"] THEN
  SUBGOAL_THEN
   `(ah:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (bh:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (uh:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (vh:(1->num)->A) IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ah"; "bh"; "uh"; "vh"] THEN REWRITE_TAC[RING_SUM];
    ALL_TAC] THEN
  MAP_EVERY (fun (p,j) ->
    MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `w:B`;
                   `c:(1->num)->A`; `d:(1->num)->A`; p; j]
      RATFUNSUBST_EVAL_HOMOG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`a:(1->num)->A`,`m:num`; `b:(1->num)->A`,`m:num`;
    `u:(1->num)->A`,`k:num`; `v:(1->num)->A`,`k:num`] THEN
  MAP_EVERY EXISTS_TAC [`ah:(1->num)->A`; `bh:(1->num)->A`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ring_add l (ring_mul l (ratfun_eval f l iota a w)
                           (ratfun_eval f l iota u w))
               (ring_mul l (ratfun_eval f l iota b w)
                           (ratfun_eval f l (iota:((1->num)->A)->B) v w)) =
    ring_1 l`
  ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL RATFUN_EVAL_HOM) THEN
    ASM_SMT_TAC[RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL;
      RING_HOMOMORPHISM_1; RING_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1)) ah uh)
             (ring_mul (poly_ring f (:1)) bh vh) =
    ring_pow (poly_ring f (:1)) (d:(1->num)->A) (m + k)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [ring_monomorphism]) THEN
    ASM_SIMP_TAC[RING_ADD; RING_MUL; RING_POW] THEN
    (let th = ASSUME
      `ring_homomorphism (poly_ring f (:1),l) (iota:((1->num)->A)->B)` in
     ASM_SIMP_TAC[MATCH_MP RING_HOMOMORPHISM_ADD th;
                  MATCH_MP RING_HOMOMORPHISM_MUL th;
                  MATCH_MP RING_HOMOMORPHISM_POW th; RING_MUL]) THEN
    ASM_SIMP_TAC[RING_POW_ADD; RING_HOMOMORPHISM_IN_CARRIER] THEN
    RING_TAC THEN
    ASM_SIMP_TAC[RATFUN_EVAL_IN_CARRIER; RING_POW;
      RING_HOMOMORPHISM_IN_CARRIER];
    ALL_TAC] THEN
  MAP_EVERY (fun (p,j,h) ->
    ABBREV_TAC(mk_eq(mk_var(h,`:A`),
      subst [p,`p:(1->num)->A`; j,`j:num`]
       `ring_sum f (0..j)
         (\i. ring_mul f (coeff i (p:(1->num)->A))
                (ring_mul f (ring_pow f (coeff n (c:(1->num)->A)) i)
                  (ring_pow f (coeff n (d:(1->num)->A)) (j - i))))`)))
   [`a:(1->num)->A`,`m:num`,"la"; `b:(1->num)->A`,`m:num`,"lb";
    `u:(1->num)->A`,`k:num`,"lu"; `v:(1->num)->A`,`k:num`,"lv"] THEN
  MAP_EVERY (fun (p,j) ->
    MP_TAC(ISPECL [`f:A ring`; p; `c:(1->num)->A`; `d:(1->num)->A`; j; `n:num`]
      RATFUNSUBST_LEAD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`a:(1->num)->A`,`m:num`; `b:(1->num)->A`,`m:num`;
    `u:(1->num)->A`,`k:num`; `v:(1->num)->A`,`k:num`] THEN
  SUBGOAL_THEN
   `ring_add f (ring_mul f la lu) (ring_mul f lb lv) =
    ring_pow f (coeff n (d:(1->num)->A)) (m + k)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `poly_lead f (m * n + k * n)
        (ring_add (poly_ring f (:1)) (ring_mul (poly_ring f (:1)) ah uh)
                  (ring_mul (poly_ring f (:1)) bh vh))
        (ring_add f (ring_mul f la lu) (ring_mul f lb (lv:A)))`
    MP_TAC THENL
     [ASM_SMT_TAC[POLY_LEAD_ADD; POLY_LEAD_MUL];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `poly_lead f ((m + k) * n) (ring_pow (poly_ring f (:1)) d (m + k))
                  (ring_pow f (coeff n (d:(1->num)->A)) (m + k))`
    MP_TAC THENL
     [ASM_SMT_TAC[POLY_LEAD_POW; POLY_LEAD_EXISTS];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[RIGHT_ADD_DISTRIB; poly_lead] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. coeff i (a:(1->num)->A) IN ring_carrier f) /\
    (!i. coeff i (b:(1->num)->A) IN ring_carrier f) /\
    (!i. poly_const f (coeff i (a:(1->num)->A))
         IN ring_carrier(poly_ring f (:1))) /\
    (!i. poly_const f (coeff i (b:(1->num)->A))
         IN ring_carrier(poly_ring f (:1))) /\
    coeff n (c:(1->num)->A) IN ring_carrier f /\
    coeff n (d:(1->num)->A) IN ring_carrier f`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[POLY_CONST; COEFF_IN_CARRIER_ALT; IN_POLY_RING_UNIV];
    ALL_TAC] THEN
  MAP_EVERY (fun (p,q) ->
    MP_TAC(ISPECL [`f:A ring`;
                   mk_abs(`i:num`,
                     mk_comb(mk_comb(`coeff:num->((1->num)->A)->A`,`i:num`),
                             p));
                   `coeff n (d:(1->num)->A)`; `coeff n (c:(1->num)->A)`;
                   `m:num`] RATFUNSUBST_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN q (CONJUNCTS_THEN2 ASSUME_TAC
      (ASSUME_TAC o SYM))))
   [`a:(1->num)->A`,`qa:A`; `b:(1->num)->A`,`qb:A`] THEN
  MAP_EVERY (fun (p,q) ->
    MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`;
                   mk_abs(`i:num`,
                     mk_comb(`poly_const (f:A ring):A->(1->num)->A`,
                       mk_comb(mk_comb(`coeff:num->((1->num)->A)->A`,`i:num`),
                               p)));
                   `d:(1->num)->A`; `c:(1->num)->A`; `m:num`]
      RATFUNSUBST_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN q (CONJUNCTS_THEN2 ASSUME_TAC
      (ASSUME_TAC o SYM))))
   [`a:(1->num)->A`,`qa':(1->num)->A`; `b:(1->num)->A`,`qb':(1->num)->A`] THEN
  SUBGOAL_THEN `~(la = ring_0 f /\ lb = ring_0 (f:A ring))` ASSUME_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_POW_EQ_0; RING_ADD_RZERO;
     RING_MUL; RING_POW; INTEGRAL_DOMAIN_MUL_EQ_0; POLY_LEAD_IN_CARRIER;
       POLY_LEAD_PAIR_NONZERO];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_COPRIME_SYM; RATFUNSUBST_COPRIME; RING_UNIT_POLY_CONST;
     FIELD_UNIT; RING_ADD_SYM; RING_MUL; POLY_LEAD_PAIR_NONZERO];
    ASM_SMT_TAC[poly_lead; POLY_LEAD_DEG]]);;

let RATFUN_EVAL_NONZERO = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) w p.
        field f /\ field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        ratfun f l iota w /\ 1 <= ratfun_height f l iota w /\
        p IN ring_carrier(poly_ring f (:1)) /\ ~(p = ring_0(poly_ring f (:1)))
        ==> ~(ratfun_eval f l iota p w = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier l` ASSUME_TAC THENL
   [ASM_SMT_TAC[ratfun]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `w:B`]
    RATFUN_COPRIME_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(1->num)->A` (X_CHOOSE_THEN `d:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `w:B`;
                 `c:(1->num)->A`; `d:(1->num)->A`] RATFUN_HEIGHT_COPRIME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `w:B`;
                 `ring_1(poly_ring (f:A ring) (:1))`; `p:(1->num)->A`;
                 `c:(1->num)->A`; `d:(1->num)->A`] RATFUNSUBST_PAIR) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[RING_COPRIME_UNIT; RING_UNIT_1];
    ALL_TAC] THEN
  REWRITE_TAC[POLY_RING_CLAUSES; POLY_DEG_1; ARITH_RULE `MAX 0 n = n`] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:(1->num)->A` (X_CHOOSE_THEN `B:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `B = ring_0(poly_ring (f:A ring) (:1))` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_MUL_RZERO; RING_POW;
      RING_HOMOMORPHISM_IN_CARRIER; RING_COPRIME_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_COPRIME_0; POLY_DEG_EQ_0; IN_POLY_RING_UNIV;
    RATFUN_EVAL_CONST; RING_MONOMORPHISM_EQ_0; POLY_RING_CLAUSES; POLY_DEG_0;
    MULT_EQ_0; POLY_DEG_UNIT; FIELD_IMP_INTEGRAL_DOMAIN]);;

let RATFUN_HEIGHT_SUBST = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) th w.
        field f /\ field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        ring_homomorphism(l,l) th /\
        (!p. p IN ring_carrier(poly_ring f (:1))
             ==> th(iota p) = ratfun_eval f l iota p w) /\
        ratfun f l iota w /\ 1 <= ratfun_height f l iota w
        ==> !z. ratfun f l iota z
                ==> ratfun f l iota (th z) /\
                    ratfun_height f l iota (th z) =
                    ratfun_height f l iota z * ratfun_height f l iota w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:B` THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  SUBGOAL_THEN `(w:B) IN ring_carrier l /\ (z:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ratfun]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `w:B`]
    RATFUN_COPRIME_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(1->num)->A` (X_CHOOSE_THEN `d:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC_ALL RATFUN_COPRIME_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:(1->num)->A` (X_CHOOSE_THEN `b:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `w:B`;
                 `b:(1->num)->A`] RATFUN_EVAL_NONZERO) THEN
  ASM_SIMP_TAC[RING_COPRIME_IN_CARRIER] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `w:B`;
                 `c:(1->num)->A`; `d:(1->num)->A`] RATFUN_HEIGHT_COPRIME) THEN
  MP_TAC(SPEC_ALL RATFUN_HEIGHT_COPRIME) THEN
  ASM_SIMP_TAC[] THEN
  REPEAT(DISCH_THEN SUBST_ALL_TAC) THEN
  MP_TAC(SPEC_ALL RATFUNSUBST_PAIR) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:(1->num)->A` (X_CHOOSE_THEN `B:(1->num)->A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `(th:B->B) z IN ring_carrier l /\
    (iota:((1->num)->A)->B) d IN ring_carrier l /\ ~(iota d = ring_0 l) /\
    (A:(1->num)->A) IN ring_carrier(poly_ring f (:1)) /\
    (B:(1->num)->A) IN ring_carrier(poly_ring f (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER; RING_MONOMORPHISM_EQ_0;
                  RING_COPRIME_IN_CARRIER];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_POW; RING_MUL_ASSOC; RING_MUL_SYM;
    RING_HOMOMORPHISM_0; INTEGRAL_DOMAIN_MUL_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN;
    INTEGRAL_DOMAIN_POW_EQ_0; RATFUN_HEIGHT_COPRIME; ratfun;
      RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_IN_CARRIER;
        RING_COPRIME_IN_CARRIER]);;

let RATFUN_HEIGHT_ZERO = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) z.
        field f /\ field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        ratfun f l iota z /\ ratfun_height f l iota z = 0
        ==> ?c. c IN ring_carrier f /\ z = iota(poly_const f c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ratfun; ratfun_height] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?n a b. a IN ring_carrier(poly_ring f (:1)) /\
            b IN ring_carrier(poly_ring f (:1)) /\
            ~(b = ring_0(poly_ring f (:1))) /\
            poly_deg f a <= n /\ poly_deg f b <= n /\
            ring_mul l z ((iota:((1->num)->A)->B) b) = iota a`
  MP_TAC THENL
   [MAP_EVERY EXISTS_TAC
     [`MAX (poly_deg f (a:(1->num)->A)) (poly_deg f (b:(1->num)->A))`;
      `a:(1->num)->A`; `b:(1->num)->A`] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    GEN_REWRITE_TAC LAND_CONV [MINIMAL] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[LE]] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_polynomial f (a':(1->num)->A) /\ ring_polynomial f (b':(1->num)->A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[IN_POLY_RING_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `a':(1->num)->A`] POLY_DEG_EQ_0) THEN
  MP_TAC(ISPECL [`f:A ring`; `b':(1->num)->A`] POLY_DEG_EQ_0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A`
   (CONJUNCTS_THEN2 ASSUME_TAC SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `~(d:A = ring_0 f)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(poly_const f (d:A) = ring_0(poly_ring f (:1)))` THEN
    REWRITE_TAC[POLY_RING; POLY_CONST_EQ_0];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `!p. p IN ring_carrier(poly_ring f (:1))
        ==> (iota:((1->num)->A)->B) p IN ring_carrier l`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  EXISTS_TAC `ring_mul f c (ring_inv f d:A)` THEN
  ASM_SIMP_TAC[RING_MUL; RING_INV] THEN
  MATCH_MP_TAC INTEGRAL_DOMAIN_MUL_LCANCEL THEN
  MAP_EVERY EXISTS_TAC
   [`l:B ring`; `(iota:((1->num)->A)->B) (poly_const f d)`] THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN; POLY_CONST; RING_MUL; RING_INV] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_MONOMORPHISM_EQ_0];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `(iota:((1->num)->A)->B) (poly_const f c)` THEN
  CONJ_TAC THENL
   [ASM_SMT_TAC[RING_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `poly_const f (c:A) =
    ring_mul (poly_ring f (:1)) (poly_const f d)
             (poly_const f (ring_mul f c (ring_inv f d)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[POLY_RING; GSYM POLY_CONST_MUL; RING_MUL; RING_INV] THEN
    AP_TERM_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] (RING_RULE
     `ring_mul r d e = ring_1 r
      ==> (c:A) = ring_mul r d (ring_mul r c e)`)) THEN
    ASM_SIMP_TAC[FIELD_MUL_RINV; RING_INV];
    ASM_SIMP_TAC[POLY_CONST; RING_MUL; MATCH_MP RING_HOMOMORPHISM_MUL
     (ASSUME `ring_homomorphism(poly_ring f (:1),l)
                (iota:((1->num)->A)->B)`); RING_INV]]);;

(* ------------------------------------------------------------------------- *)
(* The substitution endomorphism of L for a point (x,y) of E over L.         *)
(* ------------------------------------------------------------------------- *)

let ec_fsubst = define
 `ec_fsubst(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (x,y) =
        @g. ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6)) g /\
            !u v. (u,v) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                  ==> g(ec_fembed(f,a1,a2,a3,a4,a6) (u,v)) =
                      ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                      (ec_fpoly(f,a1,a2,a3,a4,a6)) u x)
                       (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                        (ec_fpoly(f,a1,a2,a3,a4,a6)) v x) y)`;;

let ECFSUBST_QUADRATIC_EVAL0 = prove
 (`!(s:B ring) p q w.
        p IN ring_carrier s /\ q IN ring_carrier s /\ w IN ring_carrier s /\
        ring_add s (ring_pow s w 2) (ring_mul s p w) = q
        ==> ring_homomorphism(quadratic_ring s (p,q),s)
                             (\(a,b). ring_add s a (ring_mul s b w))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_homomorphism; SUBSET; FORALL_IN_IMAGE; FORALL_PAIR_THM;
    QUADRATIC_RING_CLAUSES] THEN
  REPEAT STRIP_TAC THEN TRY RING_CARRIER_TAC THEN RING_TAC);;

let ECFSUBST_QUADRATIC_EVAL = prove
 (`!(r:A ring) (s:B ring) h p q w.
        ring_homomorphism(r,s) h /\
        p IN ring_carrier r /\ q IN ring_carrier r /\ w IN ring_carrier s /\
        ring_add s (ring_pow s w 2) (ring_mul s (h p) w) = h q
        ==> ring_homomorphism(quadratic_ring r (p,q),s)
                             (\(u,v). ring_add s (h u) (ring_mul s (h v) w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\(u,v). ring_add s ((h:A->B) u) (ring_mul s (h v) w)) =
    (\(a,b). ring_add s a (ring_mul s b w)) o (\(u,v). h u,h v)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC RING_HOMOMORPHISM_COMPOSE THEN
  EXISTS_TAC `quadratic_ring (s:B ring) ((h:A->B) p,h q)` THEN
  ASM_SMT_TAC[QUADRATIC_RING_HOMOMORPHISM; ECFSUBST_QUADRATIC_EVAL0;
    RING_HOMOMORPHISM_IN_CARRIER]);;

let ECFSUBST_QUADRATIC_INJ = prove
 (`!(r:A ring) (l:B ring) p q g z.
        p IN ring_carrier r /\ q IN ring_carrier r /\
        integral_domain(quadratic_ring r (p,q)) /\
        ring_homomorphism(quadratic_ring r (p,q),l) g /\
        (!a. a IN ring_carrier r /\ ~(a = ring_0 r)
             ==> ~(g(a,ring_0 r) = ring_0 l)) /\
        z IN ring_carrier(quadratic_ring r (p,q)) /\
        ~(z = ring_0(quadratic_ring r (p,q)))
        ==> ~(g z = ring_0 l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ring_monomorphism(quadratic_ring r (p,q),quadratic_ring r (p,q))
                     (quadratic_conj (r:A ring) (p,q))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_ISOMORPHISM_IMP_MONOMORPHISM; ring_automorphism;
     RING_AUTOMORPHISM_QUADRATIC_CONJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `quadratic_norm r (p,q) (z:A#A) = ring_0 r` ASSUME_TAC THENL
   [ASM_SMT_TAC[QUADRATIC_NORM_IN_CARRIER; QUADRATIC_MUL_CONJ;
     RING_HOMOMORPHISM_MUL; RING_MUL_LZERO; RING_HOMOMORPHISM_IN_CARRIER;
       QUADRATIC_CONJ_IN_CARRIER];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL QUADRATIC_MUL_CONJ) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(ring_0 r:A,ring_0 r) = ring_0(quadratic_ring r (p,q))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[QUADRATIC_RING_CLAUSES]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_MUL_EQ_0; QUADRATIC_CONJ_IN_CARRIER] THEN
  ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0]);;

let ECFSUBST_WEIERSTRASS_EQ = prove
 (`!(r:B ring) c1 c3 x y q.
        c1 IN ring_carrier r /\ c3 IN ring_carrier r /\
        x IN ring_carrier r /\ y IN ring_carrier r /\
        ring_add r (ring_pow r y 2)
          (ring_add r (ring_mul r c1 (ring_mul r x y)) (ring_mul r c3 y)) = q
        ==> ring_add r (ring_pow r y 2)
              (ring_mul r (ring_add r (ring_mul r c1 x) c3) y) = q`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN RING_TAC);;

let EC_COORDINATE_RING_CARRIER = prove
 (`!f a1 a2 a3 a4 a6 (u:(1->num)->A) v.
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ((u,v) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6)) <=>
             u IN ring_carrier(poly_ring f (:1)) /\
             v IN ring_carrier(poly_ring f (:1)))`,
  ASM_SMT_TAC[EC_LINEAR_CUBIC; ec_coordinate_ring; QUADRATIC_RING_CLAUSES]);;

let ECFSUBST_PHI = prove
 (`!(f:A ring) (l:B ring) iota a1 a2 a3 a4 a6 x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_homomorphism(poly_ring f (:1),l) iota /\
        ec_curve(l,iota(poly_const f a1),iota(poly_const f a2),
                 iota(poly_const f a3),iota(poly_const f a4),
                 iota(poly_const f a6)) (SOME(x,y))
        ==> ring_homomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),l)
              (\(u,v). ring_add l (ratfun_eval f l iota u x)
                                  (ring_mul l (ratfun_eval f l iota v x) y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `x:B`]
    RATFUN_EVAL) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_coordinate_ring] THEN
  MATCH_MP_TAC(BETA_RULE(ISPECL
   [`poly_ring (f:A ring) (:1)`; `l:B ring`;
    `\p. ratfun_eval f l (iota:((1->num)->A)->B) p x`]
   ECFSUBST_QUADRATIC_EVAL)) THEN
  ASM_SMT_TAC[RATFUN_EVAL_LINEAR_CUBIC; ECFSUBST_WEIERSTRASS_EQ;
    EC_LINEAR_CUBIC]);;

let ECFSUBST_EXTEND = prove
 (`!(f:A ring) (l:B ring) iota a1 a2 a3 a4 a6 x y.
        field f /\ field l /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_homomorphism(poly_ring f (:1),l) iota /\
        ec_curve(l,iota(poly_const f a1),iota(poly_const f a2),
                 iota(poly_const f a3),iota(poly_const f a4),
                 iota(poly_const f a6)) (SOME(x,y)) /\
        (!p. p IN ring_carrier(poly_ring f (:1)) /\
             ~(p = ring_0(poly_ring f (:1)))
             ==> ~(ratfun_eval f l iota p x = ring_0 l))
        ==> ?g. ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),l) g /\
                !u v. (u,v) IN
                      ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                      ==> g(ec_fembed(f,a1,a2,a3,a4,a6) (u,v)) =
                          ring_add l (ratfun_eval f l iota u x)
                            (ring_mul l (ratfun_eval f l iota v x) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ring_homomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),l)
      (\(u,v). ring_add l (ratfun_eval f l (iota:((1->num)->A)->B) u x)
                          (ring_mul l (ratfun_eval f l iota v x) y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ECFSUBST_PHI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:B) IN ring_carrier l /\ (y:B) IN ring_carrier l`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  REWRITE_TAC[ec_ffield; ec_fembed] THEN
  MP_TAC(ISPECL
   [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`; `l:B ring`;
    `\(u,v). ring_add l (ratfun_eval f l (iota:((1->num)->A)->B) u x)
                        (ring_mul l (ratfun_eval f l iota v x) y)`]
   FRACTION_RING_UNIVERSAL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; REWRITE_TAC[FORALL_PAIR_THM]] THEN
  X_GEN_TAC `z:((1->num)->A)#((1->num)->A)` THEN
  SUBGOAL_THEN `integral_domain(ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_EC_COORDINATE_RING]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; FIELD_UNIT] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`poly_ring (f:A ring) (:1)`; `l:B ring`;
    `ec_linear(f:A ring,a1,a2,a3,a4,a6)`; `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`;
    `\(u,v). ring_add l (ratfun_eval f l (iota:((1->num)->A)->B) u x)
                        (ring_mul l (ratfun_eval f l iota v x) y)`;
    `z:((1->num)->A)#((1->num)->A)`]
   ECFSUBST_QUADRATIC_INJ) THEN
  ASM_SIMP_TAC[GSYM ec_coordinate_ring; EC_LINEAR_CUBIC] THEN
  ASM_SMT_TAC[RATFUN_EVAL;
    RING_HOMOMORPHISM_0; RING_MUL_LZERO; RING_ADD_RZERO]);;

let FRACTION_RING_HOMOMORPHISM_EQ = prove
 (`!(r:A ring) (s:B ring) g1 g2 z.
        integral_domain r /\
        ring_homomorphism(fraction_ring r,s) g1 /\
        ring_homomorphism(fraction_ring r,s) g2 /\
        (!a. a IN ring_carrier r
             ==> g1(ring_fractionate r {x | ring_regular r x} a) =
                 g2(ring_fractionate r {x | ring_regular r x} a)) /\
        z IN ring_carrier(fraction_ring r)
        ==> g1 z = g2 z`,
  ASM_SMT_TAC[RING_LOCALIZATION_HOMOMORPHISM_UNIQUE; fraction_ring;
    RING_MULTSYS_REGULAR]);;

let ECFSUBST_FRACTION_COMMUTE = prove
 (`!(r:A ring) g h z.
        integral_domain r /\
        ring_homomorphism(fraction_ring r,fraction_ring r) g /\
        ring_homomorphism(fraction_ring r,fraction_ring r) h /\
        (!a. a IN ring_carrier r
             ==> g(h(ring_fractionate r {x | ring_regular r x} a)) =
                 h(g(ring_fractionate r {x | ring_regular r x} a))) /\
        z IN ring_carrier(fraction_ring r)
        ==> g(h z) = h(g z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `fraction_ring(r:A ring)`;
                 `(g:(A#A->bool)->(A#A->bool)) o (h:(A#A->bool)->(A#A->bool))`;
                 `(h:(A#A->bool)->(A#A->bool)) o (g:(A#A->bool)->(A#A->bool))`;
                 `z:A#A->bool`] FRACTION_RING_HOMOMORPHISM_EQ) THEN
  ASM_SMT_TAC[o_THM; RING_HOMOMORPHISM_COMPOSE]);;

let ECFSUBST_FFIELD_COMMUTE = prove
 (`!f a1 a2 a3 a4 a6:A g h z.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) g /\
        ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) h /\
        (!a. a IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
             ==> g(h(ec_fembed(f,a1,a2,a3,a4,a6) a)) =
                 h(g(ec_fembed(f,a1,a2,a3,a4,a6) a))) /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> g(h z) = h(g z)`,
  ASM_SMT_TAC[ec_ffield; ec_fembed; ECFSUBST_FRACTION_COMMUTE;
    INTEGRAL_DOMAIN_EC_COORDINATE_RING]);;

let ECFSUBST_CONJ_RING = prove
 (`!(r:B ring) u v y p.
        u IN ring_carrier r /\ v IN ring_carrier r /\
        y IN ring_carrier r /\ p IN ring_carrier r
        ==> ring_add r u (ring_mul r v (ring_neg r (ring_add r y p))) =
            ring_add r (ring_sub r u (ring_mul r p v))
                       (ring_mul r (ring_neg r v) y)`,
  REPEAT STRIP_TAC THEN RING_TAC);;

let ECFSUBST_CONJ_CORE = prove
 (`!(f:A ring) (l:B ring) iota a1 a2 a3 a4 a6 x y sg u v.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_homomorphism(poly_ring f (:1),l) iota /\
        x IN ring_carrier l /\ y IN ring_carrier l /\
        ring_homomorphism(l,l) sg /\
        (!p. p IN ring_carrier(poly_ring f (:1)) ==> sg(iota p) = iota p) /\
        sg x = x /\
        sg y = ring_neg l (ring_add l y
                 (ring_add l (ring_mul l (iota(poly_const f a1)) x)
                             (iota(poly_const f a3)))) /\
        u IN ring_carrier(poly_ring f (:1)) /\
        v IN ring_carrier(poly_ring f (:1))
        ==> sg(ring_add l (ratfun_eval f l iota u x)
                          (ring_mul l (ratfun_eval f l iota v x) y)) =
            ring_add l
             (ratfun_eval f l iota
               (ring_sub (poly_ring f (:1)) u
                 (ring_mul (poly_ring f (:1))
                   (ec_linear(f,a1,a2,a3,a4,a6)) v)) x)
             (ring_mul l
               (ratfun_eval f l iota (ring_neg (poly_ring f (:1)) v) x) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `l:B ring`; `iota:((1->num)->A)->B`; `x:B`]
    RATFUN_EVAL) THEN
  ASM_SMT_TAC[EC_LINEAR_CUBIC; POLY_CONST;
    RATFUN_EVAL_IMAGE; RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_MUL;
    RING_HOMOMORPHISM_SUB; RING_HOMOMORPHISM_NEG; RATFUN_EVAL_LINEAR_CUBIC;
    ECFSUBST_CONJ_RING]);;

let EC_FSUBST = prove
 (`!f a1 a2 a3 a4 a6:A x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
        (!p. p IN ring_carrier(poly_ring f (:1)) /\
             ~(p = ring_0(poly_ring f (:1)))
             ==> ~(ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                 (ec_fpoly(f,a1,a2,a3,a4,a6)) p x =
                   ring_0(ec_ffield(f,a1,a2,a3,a4,a6))))
        ==> ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)) /\
            (!u v. (u,v) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                   ==> ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
                         (ec_fembed(f,a1,a2,a3,a4,a6) (u,v)) =
                       ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                       (ec_fpoly(f,a1,a2,a3,a4,a6)) u x)
                        (ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                         (ec_fpoly(f,a1,a2,a3,a4,a6)) v x)
                          y)) /\
            (!p. p IN ring_carrier(poly_ring f (:1))
                 ==> ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
                       (ec_fpoly(f,a1,a2,a3,a4,a6) p) =
                     ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                   (ec_fpoly(f,a1,a2,a3,a4,a6)) p x) /\
            ec_map (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y))
                   (ec_generic(f,a1,a2,a3,a4,a6)) = SOME(x,y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ASSUME
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))`) THEN
  REWRITE_TAC[ec_fcurve] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `x IN ring_carrier(ec_ffield(f:A ring,a1,a2,a3,a4,a6)) /\
    y IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  STRIP_ASSUME_TAC THENL [ASM_SMT_TAC[ec_curve]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `a1:A`; `a2:A`; `a3:A`; `a4:A`;
    `a6:A`; `x:ecL`; `y:ecL`] ECFSUBST_EXTEND) THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[GSYM ec_fsubst] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FIELD_RING_HOMOMORPHISM_MONOMORPHISM THEN
    ASM_SIMP_TAC[FIELD_IMP_NONTRIVIAL_RING];
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[ec_fpoly; EC_COORDINATE_RING_CARRIER; POLY_0_1_IN_RING;
      RATFUN_EVAL; RING_MUL_LZERO; RING_ADD_RZERO;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ASM_SIMP_TAC[ec_generic; ec_map; ec_X; ec_Y; EC_COORDINATE_RING_CARRIER;
      POLY_0_1_IN_RING; POLY_VAR; IN_UNIV;
      RATFUN_EVAL; RING_MUL_LZERO; RING_ADD_RZERO; RING_MUL_LID;
      RING_ADD_LZERO; RING_MONOMORPHISM_IMP_HOMOMORPHISM]]);;

let EC_FCURVE_MAP_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A th.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))
        ==> group_homomorphism(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)),
                               ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_map th)`,
  ASM_SMT_TAC[EC_FCURVE_GROUP; EC_FFIELD_BASICS; ec_fcurve;
    EC_MAP_GROUP_HOMOMORPHISM; RING_HOMOMORPHISM_IN_CARRIER;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; POLY_CONST]);;

let EC_FSUBST_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
        (!p. p IN ring_carrier(poly_ring f (:1)) /\
             ~(p = ring_0(poly_ring f (:1)))
             ==> ~(ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                 (ec_fpoly(f,a1,a2,a3,a4,a6)) p x =
                   ring_0(ec_ffield(f,a1,a2,a3,a4,a6))))
        ==> group_homomorphism(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)),
                               ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_map(ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FSUBST) THEN MP_TAC(SPEC_ALL EC_FFIELD_BASICS) THEN
  ASM_SIMP_TAC[EC_FCURVE_MAP_GROUP; POLY_CONST; RATFUN_EVAL_CONST;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

let EC_FSUBST_CONJ = prove
 (`!f a1 a2 a3 a4 a6:A x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
        (!p. p IN ring_carrier(poly_ring f (:1)) /\
             ~(p = ring_0(poly_ring f (:1)))
             ==> ~(ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                 (ec_fpoly(f,a1,a2,a3,a4,a6)) p x =
                   ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))) /\
        ec_map (ec_fconj(f,a1,a2,a3,a4,a6)) (SOME(x,y)) =
        ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y))
        ==> !z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
                ==> ec_fconj(f,a1,a2,a3,a4,a6)
                      (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y) z) =
                    ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
                      (ec_fconj(f,a1,a2,a3,a4,a6) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[ec_map; ec_neg; ec_fcurve; option_INJ; PAIR_EQ] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FCONJ_EXISTS) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[GSYM ec_fconj] THEN
  STRIP_TAC THEN
  MP_TAC(ASSUME
   `ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) (SOME(x,y))`) THEN
  REWRITE_TAC[ec_fcurve; ec_curve] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_LINEAR_CUBIC) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ECFSUBST_FFIELD_COMMUTE THEN MAP_EVERY EXISTS_TAC [`f:A ring`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] THEN
  ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; EC_FSUBST] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:(1->num)->A`; `v:(1->num)->A`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `u IN ring_carrier(poly_ring f (:1)) /\
    v IN ring_carrier(poly_ring (f:A ring) (:1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_COORDINATE_RING_CARRIER]; ALL_TAC] THEN
  ASM_SIMP_TAC[quadratic_conj; EC_COORDINATE_RING_CARRIER;
               RING_SUB; RING_MUL; RING_NEG; EC_FSUBST] THEN
  ASM_SMT_TAC[ECFSUBST_CONJ_CORE; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
    EC_FCONJ; EC_FFIELD_BASICS]);;

(* ------------------------------------------------------------------------- *)
(* Base change of the function field along a field monomorphism h: f -> k.   *)
(* ------------------------------------------------------------------------- *)

let ec_fbase = define
 `ec_fbase (h:A->B) (f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (k:B ring) =
        @g. ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(k,h a1,h a2,h a3,h a4,h a6)) g /\
            !u v. (u,v) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                  ==> g(ec_fembed(f,a1,a2,a3,a4,a6) (u,v)) =
                      ec_fembed(k,h a1,h a2,h a3,h a4,h a6) (h o u,h o v)`;;

let ECFBASE_LINEAR_CUBIC = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        ring_homomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> h o ec_linear(f,a1,a2,a3,a4,a6) =
            ec_linear(k,h a1,h a2,h a3,h a4,h a6) /\
            h o ec_cubic(f,a1,a2,a3,a4,a6) =
            ec_cubic(k,h a1,h a2,h a3,h a4,h a6)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL(ISPECL [`f:A ring`; `poly_ring (k:B ring) (:1)`;
    `\p:(1->num)->A. (h:A->B) o p`] EC_LINEAR_CUBIC_HOMOMORPHISM)) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_POLY_RINGS; POLY_COMPOSE_HOMOMORPHISM_CONST;
    POLY_COMPOSE_HOMOMORPHISM_VAR; ec_linear; ec_cubic]);;

let ECFBASE_POLY_01 = prove
 (`!f k (h:A->B).
        ring_homomorphism(f,k) h
        ==> h o (poly_0 f:(V->num)->A) = poly_0 k /\
            h o (poly_1 f:(V->num)->A) = poly_1 k`,
  ASM_SMT_TAC[poly_0; poly_1; POLY_COMPOSE_HOMOMORPHISM_CONST; RING_0; RING_1;
    RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1]);;

let ECFBASE_COORDINATE_RING = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_monomorphism(ec_coordinate_ring(f,a1,a2,a3,a4,a6),
                              ec_coordinate_ring(k,h a1,h a2,h a3,h a4,h a6))
                             (\(u,v). h o u,h o v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL ECFBASE_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_LINEAR_CUBIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`] EC_LINEAR_CUBIC) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER] THEN STRIP_TAC THEN
  REWRITE_TAC[RING_MONOMORPHISM_ALT] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`poly_ring (f:A ring) (:1)`; `poly_ring (k:B ring) (:1)`;
                   `((o):(A->B)->((1->num)->A)->((1->num)->B)) h`;
                   `ec_linear(f:A ring,a1,a2,a3,a4,a6)`;
                   `ec_cubic(f:A ring,a1,a2,a3,a4,a6)`]
      QUADRATIC_RING_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[ec_coordinate_ring] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[ETA_AX] RING_HOMOMORPHISM_POLY_RINGS) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[ec_coordinate_ring; FORALL_PAIR_THM; QUADRATIC_RING_CLAUSES;
      PAIR_EQ; IN_POLY_RING_UNIV; POLY_RING_CLAUSES] THEN
    ASM_SMT_TAC[POLY_EQ_0_MONOMORPHIC_IMAGE]]);;

let ECFBASE_EXISTS = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        field f /\ field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ?g. ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                                  ec_ffield(k,h a1,h a2,h a3,h a4,h a6)) g /\
                !u v. (u,v) IN
                      ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                      ==> g(ec_fembed(f,a1,a2,a3,a4,a6) (u,v)) =
                          ec_fembed(k,h a1,h a2,h a3,h a4,h a6)
                            (h o u,h o v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`] EC_FFIELD_BASICS) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL ECFBASE_COORDINATE_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL INTEGRAL_DOMAIN_EC_COORDINATE_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_ffield(k:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
                 `ec_fembed(k:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) o
                  (\(u:(1->num)->A,v:(1->num)->A). (h:A->B) o u,h o v)`]
    FRACTION_RING_UNIVERSAL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_COMPOSE;
        RING_MONOMORPHISM_IMP_HOMOMORPHISM];
      ASM_SIMP_TAC[INTEGRAL_DOMAIN_REGULAR; o_THM; FIELD_UNIT] THEN
      ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0; RING_HOMOMORPHISM_IN_CARRIER;
        RING_MONOMORPHISM_IMP_HOMOMORPHISM]];
    ASM_SMT_TAC[ec_ffield; ec_fembed; o_THM]]);;

let ECFBASE_FCONJ_EMBED = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> !x. x IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                ==> ec_fconj(f,a1,a2,a3,a4,a6)
                      (ec_fembed(f,a1,a2,a3,a4,a6) x) =
                    ec_fembed(f,a1,a2,a3,a4,a6)
                      (quadratic_conj (poly_ring f (:1))
                         (ec_linear(f,a1,a2,a3,a4,a6),
                          ec_cubic(f,a1,a2,a3,a4,a6)) x)`,
  ASM_SMT_TAC[EC_FCONJ_EXISTS; ec_fconj]);;

let EC_FBASE = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        field f /\ field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(k,h a1,h a2,h a3,h a4,h a6))
                             (ec_fbase h (f,a1,a2,a3,a4,a6) k) /\
            (!u v. (u,v) IN ring_carrier(ec_coordinate_ring(f,a1,a2,a3,a4,a6))
                   ==> ec_fbase h (f,a1,a2,a3,a4,a6) k
                         (ec_fembed(f,a1,a2,a3,a4,a6) (u,v)) =
                       ec_fembed(k,h a1,h a2,h a3,h a4,h a6) (h o u,h o v)) /\
            (!p. p IN ring_carrier(poly_ring f (:1))
                 ==> ec_fbase h (f,a1,a2,a3,a4,a6) k
                       (ec_fpoly(f,a1,a2,a3,a4,a6) p) =
                     ec_fpoly(k,h a1,h a2,h a3,h a4,h a6) (h o p)) /\
            ec_map (ec_fbase h (f,a1,a2,a3,a4,a6) k)
                   (ec_generic(f,a1,a2,a3,a4,a6)) =
            ec_generic(k,h a1,h a2,h a3,h a4,h a6) /\
            (!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
                 ==> ec_fbase h (f,a1,a2,a3,a4,a6) k
                       (ec_fconj(f,a1,a2,a3,a4,a6) z) =
                     ec_fconj(k,h a1,h a2,h a3,h a4,h a6)
                       (ec_fbase h (f,a1,a2,a3,a4,a6) k z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN
   `(h:A->B) a1 IN ring_carrier k /\ h a2 IN ring_carrier k /\
    h a3 IN ring_carrier k /\ h a4 IN ring_carrier k /\ h a6 IN ring_carrier k`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_HOMOMORPHISM_IN_CARRIER]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL ECFBASE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN REWRITE_TAC[GSYM ec_fbase] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "hom") (LABEL_TAC "emb")) THEN
  MP_TAC(SPEC_ALL EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`] EC_FFIELD_BASICS) THEN
  MP_TAC(SPEC_ALL EC_LINEAR_CUBIC) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`] EC_LINEAR_CUBIC) THEN
  MP_TAC(SPEC_ALL ECFBASE_LINEAR_CUBIC) THEN
  MP_TAC(REWRITE_RULE[ETA_AX] (ISPECL
   [`f:A ring`; `k:B ring`; `h:A->B`; `(:1)`]
   RING_HOMOMORPHISM_POLY_RINGS)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[FIELD_HOMOMORPHISM_IMP_MONOMORPHISM; RING_1;
     RING_HOMOMORPHISM_1; FIELD_NONTRIVIAL];
    ASM_SIMP_TAC[ec_fpoly; ec_coordinate_ring; QUADRATIC_RING_CLAUSES;
      POLY_0_1_IN_RING; ECFBASE_POLY_01];
    MP_TAC(SPEC_ALL EC_COORDINATE_RING_ELEMENTS) THEN
    ASM_SIMP_TAC[ec_X; ec_Y; ec_generic; ec_map; ECFBASE_POLY_01;
      POLY_COMPOSE_HOMOMORPHISM_VAR];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL EC_FCONJ) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`] EC_FCONJ) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
             CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`ec_coordinate_ring(f:A ring,a1,a2,a3,a4,a6)`;
    `ec_ffield(k:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6)`;
    `ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k o ec_fconj(f,a1,a2,a3,a4,a6)`;
    `ec_fconj(k:B ring,(h:A->B) a1,h a2,h a3,h a4,h a6) o
     ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k`]
   FRACTION_RING_HOMOMORPHISM_EQ) THEN
  REWRITE_TAC[o_THM; GSYM ec_ffield; GSYM ec_fembed] THEN
  DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th) THEN
  ASM_SIMP_TAC[INTEGRAL_DOMAIN_EC_COORDINATE_RING] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[RING_HOMOMORPHISM_COMPOSE];
    ASM_SIMP_TAC[RING_HOMOMORPHISM_COMPOSE];
    ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  ASM_SMT_TAC[ec_coordinate_ring; QUADRATIC_RING_CLAUSES;
    IN_RING_POLYNOMIAL_CARRIER_COMPOSE; RING_SUB; RING_MUL; RING_NEG;
    ECFBASE_FCONJ_EMBED; quadratic_conj; RING_HOMOMORPHISM_SUB;
    RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_NEG]);;

let EC_FBASE_GROUP = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        field f /\ field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> group_homomorphism(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)),
                               ec_group(ec_fcurve(k,h a1,h a2,h a3,h a4,h a6)))
                              (ec_map(ec_fbase h (f,a1,a2,a3,a4,a6) k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL EC_FCURVE_GROUP) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(SPEC_ALL EC_FFIELD_BASICS) THEN
  MP_TAC(ISPECL [`k:B ring`; `(h:A->B) a1`; `(h:A->B) a2`; `(h:A->B) a3`;
                 `(h:A->B) a4`; `(h:A->B) a6`] EC_FFIELD_BASICS) THEN
  ASM_SIMP_TAC[RING_HOMOMORPHISM_IN_CARRIER] THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ec_fbase (h:A->B) (f,a1,a2,a3,a4,a6) k
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
            ec_fpoly(k,h a1,h a2,h a3,h a4,h a6) (poly_const k (h c))`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_CONST; EC_FBASE] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM; POLY_CONST];
      ASM_SIMP_TAC[POLY_COMPOSE_HOMOMORPHISM_CONST]];
    ALL_TAC] THEN
  ASM_SMT_TAC[ec_fcurve; EC_MAP_GROUP_HOMOMORPHISM;
    EC_FBASE]);;

(* ------------------------------------------------------------------------- *)
(* Maps of points induced by maps of the coordinates.                        *)
(* ------------------------------------------------------------------------- *)

let EC_MAP_COMPOSE = prove
 (`!(g:B->C) (h:A->B) p. ec_map g (ec_map h p) = ec_map (g o h) p`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; o_THM]);;

let EC_MAP_EQ_CURVE = prove
 (`!(l:B ring) e1 e2 e3 e4 e6 (g:B->C) h p.
        (!z. z IN ring_carrier l ==> g z = h z) /\
        ec_curve(l,e1,e2,e3,e4,e6) p
        ==> ec_map g p = ec_map h p`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve]);;

let EC_MAP_COMMUTE_CURVE = prove
 (`!(l:B ring) e1 e2 e3 e4 e6 (g:B->B) h.
        (!z. z IN ring_carrier l ==> g(h z) = h(g z))
        ==> !p. ec_curve(l,e1,e2,e3,e4,e6) p
                ==> ec_map g (ec_map h p) = ec_map h (ec_map g p)`,
  ASM_SIMP_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_curve]);;

let EC_MAP_FIXED_X = prove
 (`!f a1 a2 a3 a4 a6 (g:A->A) x y.
        integral_domain f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ring_homomorphism(f,f) g /\
        g a1 = a1 /\ g a2 = a2 /\ g a3 = a3 /\ g a4 = a4 /\ g a6 = a6 /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\ g x = x
        ==> ec_map g (SOME(x,y)) = SOME(x,y) \/
            ec_map g (SOME(x,y)) = ec_neg(f,a1,a2,a3,a4,a6) (SOME(x,y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `f:A ring`; `g:A->A`; `a1:A`; `a2:A`; `a3:A`;
                 `a4:A`; `a6:A`; `SOME(x:A,y:A)`] EC_CURVE_MAP) THEN
  ASM_REWRITE_TAC[ec_map] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `x:A`; `y:A`; `(g:A->A) y`] EC_CURVE_SAME_X) THEN
  ASM_REWRITE_TAC[ec_neg; option_INJ; PAIR_EQ] THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> p \/ q ==> p \/ r`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_curve]) THEN
  W(MATCH_MP_TAC o RING_RULE o snd) THEN
  ASM_SIMP_TAC[RING_ADD; RING_MUL]);;

let EC_FFROB_COMMUTE = prove
 (`!f a1 a2 a3 a4 a6:A th.
        ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th
        ==> !p. ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) p
                ==> ec_map th (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)) p) =
                    ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)) (ec_map th p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ec_fcurve] THEN
  MATCH_MP_TAC EC_MAP_COMMUTE_CURVE THEN REWRITE_TAC[ec_ffrob] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP RING_HOMOMORPHISM_POW) THEN SIMP_TAC[]);;

let EC_HEIGHT_SUBST = prove
 (`!(f:A ring) (l:B ring) (iota:((1->num)->A)->B) th w p.
        field f /\ field l /\ ring_monomorphism(poly_ring f (:1),l) iota /\
        ring_homomorphism(l,l) th /\
        (!q. q IN ring_carrier(poly_ring f (:1))
             ==> th(iota q) = ratfun_eval f l iota q w) /\
        ratfun f l iota w /\ 1 <= ratfun_height f l iota w /\
        ec_rational f l iota p
        ==> ec_rational f l iota (ec_map th p) /\
            ec_height f l iota (ec_map th p) =
            ec_height f l iota p * ratfun_height f l iota w`,
  REPLICATE_TAC 5 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_map; ec_rational;
              ec_height; MULT_CLAUSES] THEN
  ASM_SMT_TAC[RATFUN_HEIGHT_SUBST]);;

let EC_HEIGHT_POS = prove
 (`!(f:A ring) (l:B ring) iota p.
        1 <= ec_height f l iota p ==> ?x y. p = SOME(x,y)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_height] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Odd points, with sigma(p) = -p for the conjugation sigma of L over F(t).  *)
(* ------------------------------------------------------------------------- *)

let ec_fodd = define
 `ec_fodd(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) p <=>
        p IN group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
        ec_map (ec_fconj(f,a1,a2,a3,a4,a6)) p =
        group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p`;;

let EC_FCONJ_GROUP = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> group_homomorphism(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)),
                               ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_map(ec_fconj(f,a1,a2,a3,a4,a6)))`,
  ASM_SIMP_TAC[EC_FCURVE_MAP_GROUP; EC_FCONJ; POLY_CONST]);;

let ABELIAN_GROUP_ODD_SUBGROUP = prove
 (`!G (s:A->A).
        abelian_group G /\ group_homomorphism(G,G) s
        ==> s(group_id G) = group_inv G (group_id G) /\
            (!p q. p IN group_carrier G /\ q IN group_carrier G /\
                   s p = group_inv G p /\ s q = group_inv G q
                   ==> s(group_mul G p q) = group_inv G (group_mul G p q)) /\
            (!p. p IN group_carrier G /\ s p = group_inv G p
                 ==> s(group_inv G p) = group_inv G (group_inv G p)) /\
            (!p n. p IN group_carrier G /\ s p = group_inv G p
                   ==> s(group_zpow G p n) = group_inv G (group_zpow G p n))`,
  ASM_SMT_TAC[group_homomorphism; GROUP_INV_ID; GROUP_INV_MUL; abelian_group;
    GROUP_HOMOMORPHISM_ZPOW; GROUP_INV_ZPOW]);;

let EC_FODD_SUBGROUP = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_fodd(f,a1,a2,a3,a4,a6)
              (group_id(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))) /\
            ec_fodd(f,a1,a2,a3,a4,a6) (ec_generic(f,a1,a2,a3,a4,a6)) /\
            (!p q. ec_fodd(f,a1,a2,a3,a4,a6) p /\ ec_fodd(f,a1,a2,a3,a4,a6) q
                   ==> ec_fodd(f,a1,a2,a3,a4,a6)
                 (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p q)) /\
            (!p. ec_fodd(f,a1,a2,a3,a4,a6) p
                 ==> ec_fodd(f,a1,a2,a3,a4,a6)
                 (group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p)) /\
            (!p n. ec_fodd(f,a1,a2,a3,a4,a6) p
                   ==> ec_fodd(f,a1,a2,a3,a4,a6)
                 (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p n))`,
  ASM_SMT_TAC[EC_FCURVE_GROUP; EC_GENERIC_ODD; ec_fodd; IN;
    ABELIAN_GROUP_ODD_SUBGROUP; EC_FCONJ_GROUP; GROUP_ID; GROUP_MUL; GROUP_INV;
    GROUP_ZPOW]);;

let EC_FODD_RATIONAL = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fodd(f,a1,a2,a3,a4,a6) p
        ==> ec_rational f (ec_ffield(f,a1,a2,a3,a4,a6))
                          (ec_fpoly(f,a1,a2,a3,a4,a6)) p`,
  ASM_SMT_TAC[ec_fodd; EC_ODD_RATIONAL; EC_FCURVE_GROUP; IN]);;

let EC_FODD_PARALLELOGRAM = prove
 (`!f a1 a2 a3 a4 a6:A p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fodd(f,a1,a2,a3,a4,a6) p /\ ec_fodd(f,a1,a2,a3,a4,a6) q
        ==> ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_fpoly(f,a1,a2,a3,a4,a6))
              (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p q) +
            ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                        (ec_fpoly(f,a1,a2,a3,a4,a6))
              (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p
                 (group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) q)) =
            2 * ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                            (ec_fpoly(f,a1,a2,a3,a4,a6)) p +
            2 * ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                            (ec_fpoly(f,a1,a2,a3,a4,a6)) q`,
  ASM_SMT_TAC[EC_FODD_SUBGROUP; EC_FCURVE_GROUP; ec_fodd; IN; EC_FODD_RATIONAL;
    ec_fcurve; EC_PARALLELOGRAM; EC_FFIELD_BASICS]);;

let EC_FODD_MAP = prove
 (`!f a1 a2 a3 a4 a6:A th.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) th /\
        (!c. c IN ring_carrier f
             ==> th(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        (!z. z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
             ==> ec_fconj(f,a1,a2,a3,a4,a6) (th z) =
                 th(ec_fconj(f,a1,a2,a3,a4,a6) z))
        ==> !p. ec_fodd(f,a1,a2,a3,a4,a6) p
                ==> ec_fodd(f,a1,a2,a3,a4,a6) (ec_map th p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FCURVE_MAP_GROUP) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!p. ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)) p
        ==> ec_map (ec_fconj(f,a1,a2,a3,a4,a6)) (ec_map th p) =
            ec_map th (ec_map (ec_fconj(f,a1,a2,a3,a4,a6)) p)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ec_fcurve] THEN MATCH_MP_TAC EC_MAP_COMMUTE_CURVE THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SMT_TAC[ec_fodd; IN; group_homomorphism; IN_IMAGE; EC_FCURVE_GROUP]);;

let EC_FODD_FROB = prove
 (`!f a1 a2 a3 a4 a6:A p.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fodd(f,a1,a2,a3,a4,a6) p
        ==> ec_fodd(f,a1,a2,a3,a4,a6) (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)) p)`,
  ASM_SMT_TAC[EC_FODD_MAP; EC_FFROB]);;

let EC_FODD_SUBST_SETUP = prove
 (`!f a1 a2 a3 a4 a6:A x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fodd(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        1 <= ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fpoly(f,a1,a2,a3,a4,a6)) (SOME(x,y))
        ==> group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) =
            ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) /\
            ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
            ec_map (ec_fconj(f,a1,a2,a3,a4,a6)) (SOME(x,y)) =
            ec_neg(ec_fcurve(f,a1,a2,a3,a4,a6)) (SOME(x,y)) /\
            ratfun f (ec_ffield(f,a1,a2,a3,a4,a6))
                     (ec_fpoly(f,a1,a2,a3,a4,a6)) x /\
            1 <= ratfun_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                                 (ec_fpoly(f,a1,a2,a3,a4,a6)) x /\
            !p. p IN ring_carrier(poly_ring f (:1)) /\
                ~(p = ring_0(poly_ring f (:1)))
                ==> ~(ratfun_eval f (ec_ffield(f,a1,a2,a3,a4,a6))
                                    (ec_fpoly(f,a1,a2,a3,a4,a6)) p x =
                      ring_0(ec_ffield(f,a1,a2,a3,a4,a6)))`,
  ASM_SMT_TAC[EC_FFIELD_BASICS; EC_FCURVE_GROUP; EC_FODD_RATIONAL; ec_height;
    ec_rational; ec_fodd; IN; RATFUN_EVAL_NONZERO]);;

let EC_FODD_SUBST = prove
 (`!f a1 a2 a3 a4 a6:A x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fodd(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        1 <= ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fpoly(f,a1,a2,a3,a4,a6)) (SOME(x,y))
        ==> group_homomorphism(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)),
                               ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_map(ec_fsubst(f,a1,a2,a3,a4,a6) (x,y))) /\
            ec_map (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y))
                   (ec_generic(f,a1,a2,a3,a4,a6)) = SOME(x,y) /\
            (!p. ec_fodd(f,a1,a2,a3,a4,a6) p
                 ==> ec_fodd(f,a1,a2,a3,a4,a6)
                       (ec_map (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)) p) /\
                     ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                                 (ec_fpoly(f,a1,a2,a3,a4,a6))
                       (ec_map (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)) p) =
                     ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                                 (ec_fpoly(f,a1,a2,a3,a4,a6)) p *
                     ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                                 (ec_fpoly(f,a1,a2,a3,a4,a6)) (SOME(x,y))) /\
            (FINITE(ring_carrier f)
             ==> !p. p IN group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                     ==> ec_map (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y))
                           (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)) p) =
                         ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                           (ec_map (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FFIELD_BASICS) THEN
  MP_TAC(SPEC_ALL EC_FODD_SUBST_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FSUBST_CONJ) THEN
  MP_TAC(SPEC_ALL EC_FSUBST_GROUP) THEN
  MP_TAC(SPEC_ALL EC_FSUBST) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `th = ec_fsubst(f:A ring,a1,a2,a3,a4,a6) (x,y)` THEN
  STRIP_TAC THEN DISCH_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> th(ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)) =
            ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[POLY_CONST; RATFUN_EVAL_CONST;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    ALL_TAC] THEN
  ASM_SMT_TAC[IN; EC_FFROB_COMMUTE; RING_MONOMORPHISM_IMP_HOMOMORPHISM;
    EC_FODD_MAP; EC_HEIGHT_SUBST; EC_FODD_RATIONAL; ec_height]);;

let EC_FODD_SUBST_RING = prove
 (`!f a1 a2 a3 a4 a6:A x y.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fodd(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
        1 <= ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fpoly(f,a1,a2,a3,a4,a6)) (SOME(x,y))
        ==> ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(f,a1,a2,a3,a4,a6))
                             (ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)) /\
            (!c. c IN ring_carrier f
                 ==> ec_fsubst(f,a1,a2,a3,a4,a6) (x,y)
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c))`,
  ASM_SIMP_TAC[EC_FFIELD_BASICS; EC_FODD_SUBST_SETUP; EC_FSUBST;
    RING_MONOMORPHISM_IMP_HOMOMORPHISM; POLY_CONST; RATFUN_EVAL_CONST]);;

let EC_FODD_FIXED = prove
 (`!f a1 a2 a3 a4 a6:A g p.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ring_homomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                          ec_ffield(f,a1,a2,a3,a4,a6)) g /\
        (!c. c IN ring_carrier f
             ==> g(ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) /\
        ec_fodd(f,a1,a2,a3,a4,a6) p /\
        ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                    (ec_fpoly(f,a1,a2,a3,a4,a6)) p = 0
        ==> ec_map g p = p \/
            ec_map g p = group_inv (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FODD_RATIONAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL EC_FCURVE_GROUP) THEN
  MP_TAC(SPEC_ALL EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ec_rational f (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f:A ring,a1,a2,a3,a4,a6)) p` THEN
  UNDISCH_TAC `ec_height f (ec_ffield(f,a1,a2,a3,a4,a6))
                 (ec_fpoly(f:A ring,a1,a2,a3,a4,a6)) p = 0` THEN
  UNDISCH_TAC `ec_fodd(f:A ring,a1,a2,a3,a4,a6) p` THEN
  ASM_SIMP_TAC[ec_fodd; IN] THEN
  SPEC_TAC(`p:(ecL#ecL)option`,`p:(ecL#ecL)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; ec_rational; ec_height] THEN
  ASM_SMT_TAC[ec_map; RATFUN_HEIGHT_ZERO; ec_fcurve; EC_MAP_FIXED_X;
    FIELD_IMP_INTEGRAL_DOMAIN; RING_HOMOMORPHISM_IN_CARRIER; POLY_CONST;
      RING_MONOMORPHISM_IMP_HOMOMORPHISM]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_eccomp_iface;;
type_invention_error := ellport_eccomp_tie;;
