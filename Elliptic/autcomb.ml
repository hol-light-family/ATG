(* ========================================================================= *)
(* The endomorphisms [m] + [n] g of an elliptic curve, for an automorphism   *)
(* g of the curve, as maps on the points; multiplication by the Gaussian     *)
(* integers on y^2 = x^3 + a x.                                              *)
(*                                                                           *)
(* For a Weierstrass curve E over a field and a change of variables g,       *)
(* ec_aut_comb E g (m,n) Q is the point [m]Q + [n]g(Q). When g is an         *)
(* automorphism of E (an element of ec_aut E) this is an endomorphism of the *)
(* group of points (EC_AUT_COMB_HOM, EC_AUT_COMB_IN_CARRIER), additive in    *)
(* the pair (m,n) (EC_AUT_COMB_ADD, EC_AUT_COMB_NEG); it is [m] for n = 0    *)
(* and g o [n] for m = 0 (EC_AUT_COMB_INT, EC_AUT_COMB_COV), so (1,0) acts   *)
(* as the identity and (0,1) as g (EC_AUT_COMB_ONE, EC_AUT_COMB_COV_POINT).  *)
(* Two such endomorphisms commute (EC_AUT_COMB_COMMUTE), they commute with   *)
(* the integer multiples (EC_AUT_COMB_ZPOW), and they are compatible with    *)
(* base change along a monomorphism of fields (EC_AUT_COMB_MAP).             *)
(* EC_AUT_COMB_GROUP rewrites a combination written with group_mul and       *)
(* group_zpow into ec_aut_comb.                                              *)
(*                                                                           *)
(* On y^2 = x^3 + a x over a field containing i with i^2 = -1, the map       *)
(* iota(x,y) = (-x,i y) is an automorphism of the curve and of its group of  *)
(* points, with iota o iota = -1 (EC_AUT_SQRT_MINUS1,                        *)
(* EC_COV_POINT_SQRT_MINUS1). The pairs (m,n) then act as the Gaussian       *)
(* integers m + n i: [c]([c']Q) = [c c']Q (EC_AUT_COMB_MUL), and a point of  *)
(* infinite order is annihilated only by 0 (EC_AUT_COMB_EQ_NONE: the         *)
(* conjugate of c takes [c]Q to [m^2 + n^2]Q). No hypothesis on the          *)
(* characteristic or on the discriminant is needed: the group is that of the *)
(* nonsingular points.                                                       *)
(*                                                                           *)
(* Reference: Silverman, "The Arithmetic of Elliptic Curves", III.4 and      *)
(* III.10 (automorphisms and the endomorphism ring).                         *)
(* ========================================================================= *)
(* Pruned for this repository: 29 of the 30 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/gauss.ml";;
needs "Elliptic/ecautend.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_autcomb_iface = !the_interface;;
let ellport_autcomb_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The point [m]Q + [n]g(Q).                                                 *)
(* ------------------------------------------------------------------------- *)

let ec_aut_comb = define
 `ec_aut_comb (k:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (g:A#A#A#A)
              (m:int,n:int) (Q:(A#A)option) =
        ec_add (k,a1,a2,a3,a4,a6)
         (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) Q m)
         (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) (ec_cov_point k g Q) n)`;;

(* ------------------------------------------------------------------------- *)
(* Combinations x^m y^n in an abelian group, and x^m c(x)^n for an           *)
(* endomorphism c.                                                           *)
(* ------------------------------------------------------------------------- *)

let GAC_COMB_ADD = prove
 (`!G (x:A) y (m:int) (n:int) (m':int) (n':int).
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_zpow G x (m + m')) (group_zpow G y (n + n')) =
            group_mul G
             (group_mul G (group_zpow G x m) (group_zpow G y n))
             (group_mul G (group_zpow G x m') (group_zpow G y n'))`,
  ASM_SMT_TAC[GROUP_ZPOW_ADD; ABELIAN_GROUP_MUL_MUL_SWAP; GROUP_ZPOW]);;

let GAC_COMB_NEG = prove
 (`!G (x:A) y (m:int) (n:int).
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G (group_zpow G x (--m)) (group_zpow G y (--n)) =
            group_inv G (group_mul G (group_zpow G x m) (group_zpow G y n))`,
  ASM_SMT_TAC[GROUP_ZPOW_NEG; GROUP_INV_MUL; GROUP_ZPOW; abelian_group]);;

let GAC_HOM_CARRIER = prove
 (`!G (c:A->A) x.
        group_homomorphism(G,G) c /\ x IN group_carrier G
        ==> c x IN group_carrier G`,
  ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]);;

let GAC_COMB_COMPOSE = prove
 (`!G (c:A->A) x (m:int) (n:int) (m':int) (n':int).
        abelian_group G /\ group_homomorphism(G,G) c /\ x IN group_carrier G
        ==> group_mul G
             (group_zpow G
               (group_mul G (group_zpow G x m') (group_zpow G (c x) n')) m)
             (group_zpow G
               (c(group_mul G (group_zpow G x m') (group_zpow G (c x) n')))
               n) =
            group_mul G
             (group_mul G (group_zpow G x (m' * m))
                          (group_zpow G (c x) (n' * m + m' * n)))
             (group_zpow G (c(c x)) (n' * n))`,
  REPEAT STRIP_TAC THEN
  ASM_SMT_TAC[GAC_HOM_CARRIER; GROUP_HOMOMORPHISM_MUL; GROUP_HOMOMORPHISM_ZPOW;
    GROUP_ZPOW; ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW_MUL; GROUP_ZPOW_ADD;
    GROUP_MUL_ASSOC; GROUP_MUL]);;

let GAC_COMB_COMMUTE = prove
 (`!G (c:A->A) x (m:int) (n:int) (m':int) (n':int).
        abelian_group G /\ group_homomorphism(G,G) c /\ x IN group_carrier G
        ==> group_mul G
             (group_zpow G
               (group_mul G (group_zpow G x m') (group_zpow G (c x) n')) m)
             (group_zpow G
               (c(group_mul G (group_zpow G x m') (group_zpow G (c x) n')))
               n) =
            group_mul G
             (group_zpow G
               (group_mul G (group_zpow G x m) (group_zpow G (c x) n)) m')
             (group_zpow G
               (c(group_mul G (group_zpow G x m) (group_zpow G (c x) n)))
               n')`,
  ASM_SMT_TAC[GAC_COMB_COMPOSE]);;

let GAC_COMB_MUL = prove
 (`!G (c:A->A) x (m:int) (n:int) (m':int) (n':int).
        abelian_group G /\ group_homomorphism(G,G) c /\
        x IN group_carrier G /\ c(c x) = group_inv G x
        ==> group_mul G
             (group_zpow G
               (group_mul G (group_zpow G x m') (group_zpow G (c x) n')) m)
             (group_zpow G
               (c(group_mul G (group_zpow G x m') (group_zpow G (c x) n')))
               n) =
            group_mul G (group_zpow G x (m * m' - n * n'))
                        (group_zpow G (c x) (m * n' + n * m'))`,
  ASM_SMT_TAC[GAC_HOM_CARRIER; GROUP_HOMOMORPHISM_MUL; GROUP_HOMOMORPHISM_ZPOW;
    GROUP_ZPOW; GROUP_ZPOW_INV; abelian_group; SEN_ABELIAN_ZPOW2_LIN]);;

let GAC_COMB_ZPOW = prove
 (`!G (c:A->A) x (m:int) (n:int) (j:int).
        group_homomorphism(G,G) c /\ x IN group_carrier G
        ==> group_mul G (group_zpow G (group_zpow G x j) m)
                        (group_zpow G (c(group_zpow G x j)) n) =
            group_mul G (group_zpow G x (j * m))
                        (group_zpow G (c x) (j * n))`,
  ASM_SMT_TAC[GAC_HOM_CARRIER; GROUP_HOMOMORPHISM_ZPOW; GROUP_ZPOW_MUL]);;

(* ------------------------------------------------------------------------- *)
(* The combination as a map on the group of points.                          *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_COMB_GROUP = prove
 (`!k:A ring a1 a2 a3 a4 a6 g (m:int) (n:int) Q.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> group_mul (ec_group(k,a1,a2,a3,a4,a6))
             (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) Q m)
             (group_zpow (ec_group(k,a1,a2,a3,a4,a6))
                         (ec_cov_point k g Q) n) =
            ec_aut_comb (k,a1,a2,a3,a4,a6) g (m,n) Q`,
  SIMP_TAC[ec_aut_comb; EC_GROUP]);;

let GAC_EC_SETUP = prove
 (`!k:A ring a1 a2 a3 a4 a6 g.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        g IN ec_aut(k,a1,a2,a3,a4,a6)
        ==> abelian_group(ec_group(k,a1,a2,a3,a4,a6)) /\
            group_homomorphism
             (ec_group(k,a1,a2,a3,a4,a6),ec_group(k,a1,a2,a3,a4,a6))
             (ec_cov_point k g) /\
            (!Q. Q IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))
                 ==> ec_cov_point k g Q IN
                     group_carrier(ec_group(k,a1,a2,a3,a4,a6))) /\
            (!(m:int) (n:int) Q.
                 ec_aut_comb (k,a1,a2,a3,a4,a6) g (m,n) Q =
                 group_mul (ec_group(k,a1,a2,a3,a4,a6))
                  (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) Q m)
                  (group_zpow (ec_group(k,a1,a2,a3,a4,a6))
                              (ec_cov_point k g Q) n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_EC_GROUP; EC_AUT_COMB_GROUP] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [ASM_SMT_TAC[GROUP_ISOMORPHISM_IMP_HOMOMORPHISM; group_automorphism;
     EC_AUT_POINTS];
    ASM_SIMP_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE]]);;

let EC_AUT_COMB_HOM = prove
 (`!k:A ring a1 a2 a3 a4 a6 g (m:int) (n:int).
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        g IN ec_aut(k,a1,a2,a3,a4,a6)
        ==> group_homomorphism
             (ec_group(k,a1,a2,a3,a4,a6),ec_group(k,a1,a2,a3,a4,a6))
             (ec_aut_comb (k,a1,a2,a3,a4,a6) g (m,n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GAC_EC_SETUP) THEN
  SUBGOAL_THEN
   `ec_aut_comb (k:A ring,a1,a2,a3,a4,a6) g (m,n) =
    \Q. group_mul (ec_group(k,a1,a2,a3,a4,a6))
         (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) Q m)
         (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) (ec_cov_point k g Q) n)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  MATCH_MP_TAC EC_AUT_GROUP_LINCOMB_HOM THEN ASM_REWRITE_TAC[ETA_AX]);;

let EC_AUT_COMB_IN_CARRIER = prove
 (`!k:A ring a1 a2 a3 a4 a6 g (m:int) (n:int) Q.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        g IN ec_aut(k,a1,a2,a3,a4,a6) /\
        Q IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))
        ==> ec_aut_comb (k,a1,a2,a3,a4,a6) g (m,n) Q IN
            group_carrier(ec_group(k,a1,a2,a3,a4,a6))`,
  ASM_SMT_TAC[GAC_HOM_CARRIER; EC_AUT_COMB_HOM]);;

(* With the hypotheses of the lemmas below as assumptions: the facts of      *)
(* GAC_EC_SETUP, and the goal in terms of group_mul and group_inv.           *)

let GAC_EC_SETUP_TAC : tactic =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:A#A#A#A`] GAC_EC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`]
    EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    REWRITE_TAC[SYM(el 2 ths); SYM(el 3 ths)]) THEN
  ASM_REWRITE_TAC[];;

let EC_AUT_COMB_ADD = prove
 (`!k:A ring a1 a2 a3 a4 a6 g (m:int) (n:int) (m':int) (n':int) Q.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        g IN ec_aut(k,a1,a2,a3,a4,a6) /\
        Q IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))
        ==> ec_aut_comb (k,a1,a2,a3,a4,a6) g (m + m',n + n') Q =
            ec_add (k,a1,a2,a3,a4,a6)
             (ec_aut_comb (k,a1,a2,a3,a4,a6) g (m,n) Q)
             (ec_aut_comb (k,a1,a2,a3,a4,a6) g (m',n') Q)`,
  GAC_EC_SETUP_TAC THEN MATCH_MP_TAC GAC_COMB_ADD THEN ASM_SIMP_TAC[]);;

let EC_AUT_COMB_NEG = prove
 (`!k:A ring a1 a2 a3 a4 a6 g (m:int) (n:int) Q.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        g IN ec_aut(k,a1,a2,a3,a4,a6) /\
        Q IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))
        ==> ec_aut_comb (k,a1,a2,a3,a4,a6) g (--m,--n) Q =
            ec_neg (k,a1,a2,a3,a4,a6)
             (ec_aut_comb (k,a1,a2,a3,a4,a6) g (m,n) Q)`,
  GAC_EC_SETUP_TAC THEN MATCH_MP_TAC GAC_COMB_NEG THEN ASM_SIMP_TAC[]);;

let EC_AUT_COMB_INT = prove
 (`!k:A ring a1 a2 a3 a4 a6 g (m:int) Q.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> ec_aut_comb (k,a1,a2,a3,a4,a6) g (m,&0) Q =
            group_zpow (ec_group(k,a1,a2,a3,a4,a6)) Q m`,
  ASM_SMT_TAC[ec_aut_comb; GROUP_ZPOW_0; EC_GROUP; ec_add]);;

let EC_AUT_COMB_COV = prove
 (`!k:A ring a1 a2 a3 a4 a6 g (n:int) Q.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        g IN ec_aut(k,a1,a2,a3,a4,a6) /\
        Q IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))
        ==> ec_aut_comb (k,a1,a2,a3,a4,a6) g (&0,n) Q =
            ec_cov_point k g (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) Q n)`,
  ASM_SMT_TAC[GAC_EC_SETUP; GROUP_HOMOMORPHISM_ZPOW; ec_aut_comb; GROUP_ZPOW_0;
    EC_GROUP; ec_add]);;

let EC_AUT_COMB_ONE = prove
 (`!k:A ring a1 a2 a3 a4 a6 g Q.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        Q IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))
        ==> ec_aut_comb (k,a1,a2,a3,a4,a6) g (&1,&0) Q = Q`,
  SIMP_TAC[EC_AUT_COMB_INT; GROUP_ZPOW_1]);;

let EC_AUT_COMB_COV_POINT = prove
 (`!k:A ring a1 a2 a3 a4 a6 g Q.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        g IN ec_aut(k,a1,a2,a3,a4,a6) /\
        Q IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))
        ==> ec_aut_comb (k,a1,a2,a3,a4,a6) g (&0,&1) Q = ec_cov_point k g Q`,
  SIMP_TAC[EC_AUT_COMB_COV; GROUP_ZPOW_1]);;

let GAC_ZPOW_NONE = prove
 (`!f a1 a2 a3 a4 a6:A (n:int).
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\
        a3 IN ring_carrier f /\ a4 IN ring_carrier f /\
        a6 IN ring_carrier f
        ==> group_zpow (ec_group(f,a1,a2,a3,a4,a6)) NONE n = NONE`,
  ASM_SMT_TAC[EC_GROUP; GROUP_ZPOW_ID]);;

let EC_AUT_COMB_NONE = prove
 (`!k:A ring a1 a2 a3 a4 a6 g (m:int) (n:int).
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k
        ==> ec_aut_comb (k,a1,a2,a3,a4,a6) g (m,n) NONE = NONE`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_SMT_TAC[ec_aut_comb; ec_cov_point;
    GAC_ZPOW_NONE; ec_add]);;

let EC_AUT_COMB_ZPOW = prove
 (`!k:A ring a1 a2 a3 a4 a6 g (m:int) (n:int) (j:int) Q.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        g IN ec_aut(k,a1,a2,a3,a4,a6) /\
        Q IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))
        ==> ec_aut_comb (k,a1,a2,a3,a4,a6) g (m,n)
             (group_zpow (ec_group(k,a1,a2,a3,a4,a6)) Q j) =
            ec_aut_comb (k,a1,a2,a3,a4,a6) g (j * m,j * n) Q`,
  GAC_EC_SETUP_TAC THEN ASM_SIMP_TAC[GAC_COMB_ZPOW; ETA_AX]);;

let EC_AUT_COMB_COMMUTE = prove
 (`!k:A ring a1 a2 a3 a4 a6 g (m:int) (n:int) (m':int) (n':int) Q.
        field k /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        g IN ec_aut(k,a1,a2,a3,a4,a6) /\
        Q IN group_carrier(ec_group(k,a1,a2,a3,a4,a6))
        ==> ec_aut_comb (k,a1,a2,a3,a4,a6) g (m,n)
              (ec_aut_comb (k,a1,a2,a3,a4,a6) g (m',n') Q) =
            ec_aut_comb (k,a1,a2,a3,a4,a6) g (m',n')
              (ec_aut_comb (k,a1,a2,a3,a4,a6) g (m,n) Q)`,
  GAC_EC_SETUP_TAC THEN MATCH_MP_TAC GAC_COMB_COMMUTE THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Base change along a monomorphism of fields.                               *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_COMB_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 u r s t (m:int) (n:int) Q.
        field k /\ field k' /\ ring_monomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\
        a3 IN ring_carrier k /\ a4 IN ring_carrier k /\
        a6 IN ring_carrier k /\
        ~(ec_disc(k,a1,a2,a3,a4,a6) = ring_0 k) /\
        (u,r,s,t) IN ec_aut(k,a1,a2,a3,a4,a6) /\
        ec_curve(k,a1,a2,a3,a4,a6) Q
        ==> ec_map h (ec_aut_comb (k,a1,a2,a3,a4,a6) (u,r,s,t) (m,n) Q) =
            ec_aut_comb (k',h a1,h a2,h a3,h a4,h a6)
                        (h u,h r,h s,h t) (m,n) (ec_map h Q)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  MP_TAC(SPEC_ALL EC_MAP_GROUP_HOMOMORPHISM) THEN
  ASM_SMT_TAC[EC_AUT_COMB_GROUP; GROUP_HOMOMORPHISM_MUL;
    GROUP_HOMOMORPHISM_ZPOW; GROUP_ZPOW; RING_HOMOMORPHISM_IN_CARRIER;
    EC_GROUP_NONSINGULAR; ec_nonsingular; IN; GAC_EC_SETUP; WVF_COV_POINT_HOM;
    IN_EC_AUT; IN_EC_COVS]);;

(* ------------------------------------------------------------------------- *)
(* The curve y^2 = x^3 + a x over a field containing a square root i of -1:  *)
(* iota(x,y) = (-x,i y) is an automorphism whose square is the negation, and *)
(* the pairs (m,n) act as the Gaussian integers m + n i.                     *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_SQRT_MINUS1 = prove
 (`!k:A ring a i.
        field k /\ a IN ring_carrier k /\
        i IN ring_carrier k /\ ring_pow k i 2 = ring_neg k (ring_1 k)
        ==> (i,ring_0 k,ring_0 k,ring_0 k) IN
            ec_aut(k,ring_0 k,ring_0 k,ring_0 k,a,ring_0 k)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EC_AUT_EQNS; RING_0; SAU_SQRT_MINUS1_NZ] THEN
  REPEAT CONJ_TAC THEN RING_TAC);;

let GAC_COV_POINT_I_TWICE = prove
 (`!f:A ring a i Q.
        field f /\ i IN ring_carrier f /\
        ring_pow f i 2 = ring_neg f (ring_1 f) /\
        ec_curve(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f) Q
        ==> ec_cov_point f (i,ring_0 f,ring_0 f,ring_0 f)
             (ec_cov_point f (i,ring_0 f,ring_0 f,ring_0 f) Q) =
            ec_neg(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f) Q`,
  REPLICATE_TAC 3 GEN_TAC THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; CONJUNCT1 ec_cov_point;
    CONJUNCT1 ec_neg] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN REWRITE_TAC[ec_curve] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[SAU_COV_POINT_I; RING_NEG; RING_MUL; ec_neg; option_INJ;
    PAIR_EQ] THEN
  MATCH_MP_TAC(RING_RULE
   `!r i x y:A.
      i IN ring_carrier r /\ x IN ring_carrier r /\ y IN ring_carrier r /\
      ring_pow r i 2 = ring_neg r (ring_1 r)
      ==> ring_neg r (ring_neg r x) = x /\
          ring_mul r i (ring_mul r i y) =
          ring_neg r (ring_add r y (ring_add r (ring_mul r (ring_0 r) x)
                                               (ring_0 r)))`) THEN
  ASM_REWRITE_TAC[]);;

let EC_COV_POINT_SQRT_MINUS1 = prove
 (`!(f:A ring) a i.
        field f /\ a IN ring_carrier f /\
        i IN ring_carrier f /\ ring_pow f i 2 = ring_neg f (ring_1 f)
        ==> group_automorphism
              (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f))
              (ec_cov_point f (i,ring_0 f,ring_0 f,ring_0 f)) /\
            (!Q. Q IN group_carrier
                       (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f))
                 ==> ec_cov_point f (i,ring_0 f,ring_0 f,ring_0 f)
                       (ec_cov_point f (i,ring_0 f,ring_0 f,ring_0 f) Q) =
                     group_inv
                       (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f))
                       Q)`,
  ASM_SMT_TAC[EC_AUT_POINTS; RING_0; EC_AUT_SQRT_MINUS1; EC_GROUP; IN;
    GAC_COV_POINT_I_TWICE; EC_POINTS_IMP_CURVE]);;

let EC_AUT_COMB_MUL = prove
 (`!(f:A ring) a i (m:int) (n:int) (m':int) (n':int) Q.
        field f /\ a IN ring_carrier f /\
        i IN ring_carrier f /\ ring_pow f i 2 = ring_neg f (ring_1 f) /\
        Q IN group_carrier
               (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f))
        ==> ec_aut_comb (f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
                        (i,ring_0 f,ring_0 f,ring_0 f) (m,n)
              (ec_aut_comb (f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
                           (i,ring_0 f,ring_0 f,ring_0 f) (m',n') Q) =
            ec_aut_comb (f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
                        (i,ring_0 f,ring_0 f,ring_0 f)
                        (m * m' - n * n',m * n' + n * m') Q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
                 `a:A`; `ring_0 f:A`;
                 `(i:A,ring_0 f:A,ring_0 f:A,ring_0 f:A)`] GAC_EC_SETUP) THEN
  ASM_SIMP_TAC[RING_0; EC_AUT_SQRT_MINUS1; GAC_COMB_MUL;
    EC_COV_POINT_SQRT_MINUS1]);;

let GAC_INT_SQUARES = prove
 (`!m n:int. m * m + n * n = &0 ==> m = &0 /\ n = &0`,
  ASM_SMT_TAC[INT_LE_SQUARE; INT_ENTIRE]);;

let EC_AUT_COMB_EQ_NONE = prove
 (`!(f:A ring) a i (m:int) (n:int) Q.
        field f /\ a IN ring_carrier f /\
        i IN ring_carrier f /\ ring_pow f i 2 = ring_neg f (ring_1 f) /\
        Q IN group_carrier
               (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)) /\
        (!j. ~(j = &0)
             ==> ~(group_zpow
                     (ec_group(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f))
                     Q j = NONE)) /\
        ec_aut_comb (f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)
                    (i,ring_0 f,ring_0 f,ring_0 f) (m,n) Q = NONE
        ==> m = &0 /\ n = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC GAC_INT_SQUARES THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(m:int) * m + n * n`) THEN
  MATCH_MP_TAC(TAUT `q ==> (~p ==> ~q) ==> p`) THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `i:A`; `m:int`; `--n:int`; `m:int`;
                 `n:int`; `Q:(A#A)option`] EC_AUT_COMB_MUL) THEN
  ASM_SIMP_TAC[ec_aut_comb; CONJUNCT1 ec_cov_point; GAC_ZPOW_NONE; RING_0] THEN
  REWRITE_TAC[CONJUNCT1 ec_add] THEN
  REWRITE_TAC[INT_ARITH `m * m - --n * n:int = m * m + n * n`;
              INT_ARITH `m * n + --n * m:int = &0`; GROUP_ZPOW_0] THEN
  ASM_SMT_TAC[EC_GROUP; RING_0; ec_add]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_autcomb_iface;;
type_invention_error := ellport_autcomb_tie;;
