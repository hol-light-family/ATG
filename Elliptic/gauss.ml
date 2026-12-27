(* ========================================================================= *)
(* Automorphisms as endomorphisms of degree 1, endomorphisms that commute    *)
(* with a square root of -k, and the number of points of y^2 = x^3 + a x     *)
(* over a finite field in which -1 is not a square.                          *)
(*                                                                           *)
(* An automorphism (u,r,s,t) of E gives an endomorphism of degree 1, the     *)
(* change of variables applied to the generic point (ec_fauto,               *)
(* EC_FENDO_AUTO). For y^2 = x^3 + a x over a field containing i, the change *)
(* of variables (i,0,0,0) is (x,y) |-> (-x,i y) (SAU_COV_POINT_I).           *)
(*                                                                           *)
(* If q o q = -k and q commutes with an endomorphism p of degree d and trace *)
(* t, then k (4 d - t^2) is a square (EC_FENDO_CM_SQUARE): the endomorphism  *)
(* (2 p - t) o q squares to k (4 d - t^2), and its own characteristic        *)
(* equation forces that to be a square.                                      *)
(*                                                                           *)
(* Over a finite field F in which -1 is not a square, as it is when          *)
(* #F = 3 (mod 4), the curve y^2 = x^3 + a x has #F + 1 points               *)
(* (SPA_NEG1_NONSQUARE, SPA_EC_CARD_X3_AX).                                  *)
(* ========================================================================= *)
(* Pruned for this repository: 36 of the 133 theorems of this file are kept. *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecfrob.ml";;
needs "Elliptic/ecweil.ml";;
needs "Elliptic/ecjinv.ml";;

(* ------------------------------------------------------------------------- *)
(* Library/jacobi.ml (Legendre and Jacobi symbols) is written for HOL        *)
(* Light's default settings: load it with num priority and type invention    *)
(* allowed, then restore the interface and the flag exactly.                 *)
(* ------------------------------------------------------------------------- *)

let sjl_iface = !the_interface;;
let sjl_tie = !type_invention_error;;
type_invention_error := false;;
prioritize_num();;
needs "Library/jacobi.ml";;
the_interface := sjl_iface;;
type_invention_error := sjl_tie;;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_gauss_iface = !the_interface;;
let ellport_gauss_tie = !type_invention_error;;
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
(* An odd integer has the form 2 a + 1.                                      *)
(* ------------------------------------------------------------------------- *)

let SNT_INT_ODD = prove
 (`!u:int. ~(&2 divides u) ==> ?a. u = &2 * a + &1`,
  ASM_SMT_TAC[INT_REM_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Automorphisms as points of E over its function field.                     *)
(* ------------------------------------------------------------------------- *)

let ec_fauto = define
 `ec_fauto(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) (u:A,r:A,s:A,t:A) =
        ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
          ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
          ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
          ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
         (ec_generic(f,a1,a2,a3,a4,a6))`;;

(* ------------------------------------------------------------------------- *)
(* Automorphisms are endomorphisms of degree 1; the automorphism [i].        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Changes of variables commute with ring homomorphisms.                     *)
(* ------------------------------------------------------------------------- *)

let SAU_EC_MAP_COV_POINT = prove
 (`!k k' (h:A->B) u r s t x y.
        field k /\ ring_homomorphism(k,k') h /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\
        x IN ring_carrier k /\ y IN ring_carrier k
        ==> ec_map h (ec_cov_point k (u,r,s,t) (SOME(x,y))) =
            ec_cov_point k' (h u,h r,h s,h t) (SOME(h x,h y))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ec_cov_point; ec_map; option_INJ; PAIR_EQ] THEN
  FIND_ASSUM (fun fth -> FIND_ASSUM (fun hth ->
    CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV fth hth)))
    `ring_homomorphism(k,k') (h:A->B)`) `field(k:A ring)` THEN
  REWRITE_TAC[]);;

let SAU_EC_COV_MAP = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 u r s t.
        field k /\ ring_homomorphism(k,k') h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        u IN ring_carrier k /\ r IN ring_carrier k /\
        s IN ring_carrier k /\ t IN ring_carrier k /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,a1,a2,a3,a4,a6)
        ==> ec_cov(k',h a1,h a2,h a3,h a4,h a6) (h u,h r,h s,h t) =
            (k',h a1,h a2,h a3,h a4,h a6)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ec_cov; PAIR_EQ] THEN STRIP_TAC THEN
  FIND_ASSUM (fun fth -> FIND_ASSUM (fun hth ->
    RULE_ASSUM_TAC(fun th ->
      if is_eq(concl th) && is_var(rhs(concl th))
      then CONV_RULE(LAND_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV fth hth))
                    (AP_TERM `h:A->B` th)
      else th))
    `ring_homomorphism(k,k') (h:A->B)`) `field(k:A ring)` THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The embedded constants c |-> ec_fpoly E (poly_const f c).                 *)
(* ------------------------------------------------------------------------- *)

let SAU_FPOLY_CONST_HOM = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_0 f)) =
            ring_0(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f (ring_1 f)) =
            ring_1(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            (!x. x IN ring_carrier f
                 ==> ec_fpoly(f,a1,a2,a3,a4,a6)
                       (poly_const f (ring_neg f x)) =
                     ring_neg (ec_ffield(f,a1,a2,a3,a4,a6))
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x))) /\
            (!x y. x IN ring_carrier f /\ y IN ring_carrier f
                   ==> ec_fpoly(f,a1,a2,a3,a4,a6)
                         (poly_const f (ring_add f x y)) =
                       ring_add (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x))
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y))) /\
            (!x y. x IN ring_carrier f /\ y IN ring_carrier f
                   ==> ec_fpoly(f,a1,a2,a3,a4,a6)
                         (poly_const f (ring_mul f x y)) =
                       ring_mul (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x))
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f y))) /\
            (!x n. x IN ring_carrier f
                   ==> ec_fpoly(f,a1,a2,a3,a4,a6)
                         (poly_const f (ring_pow f x n)) =
                       ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
                         (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f x)) n)`,
  ASM_SMT_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM; EC_FKAPPA;
    RING_HOMOMORPHISM_0; RING_HOMOMORPHISM_1; RING_HOMOMORPHISM_NEG;
    RING_HOMOMORPHISM_ADD; RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_POW]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism, embedded in L, fixes E over L, so its ec_cov_point is a  *)
(* group automorphism of E(L); the x-coordinate of ec_fauto has height 1.    *)
(* ------------------------------------------------------------------------- *)

let SAU_FAUTO_COV = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6)
        ==> ec_cov(ec_fcurve(f,a1,a2,a3,a4,a6))
              (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
               ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) =
            ec_fcurve(f,a1,a2,a3,a4,a6) /\
            group_isomorphism
             (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)),
              ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
               (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IN_EC_AUT) THEN
  ASM_REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FFIELD_BASICS) THEN
  MP_TAC(SPEC_ALL EC_FKAPPA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c IN ring_carrier f
        ==> ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_FCOEFF_IN];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[ec_fcurve] THEN
    MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                   `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
                   `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `u:A`; `r:A`; `s:A`; `t:A`] SAU_EC_COV_MAP) THEN
    ASM_SIMP_TAC[RING_MONOMORPHISM_IMP_HOMOMORPHISM];
    DISCH_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC
   (RATOR_CONV o RAND_CONV o RAND_CONV o RAND_CONV) [GSYM th]) THEN
  REWRITE_TAC[ec_fcurve] THEN MATCH_MP_TAC EC_COV_GROUP_ISOMORPHISM THEN
  ASM_SMT_TAC[RING_MONOMORPHISM_EQ_0]);;

let SAU_FAUTO_DEG = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ ~(u = ring_0 f) /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f
        ==> ec_fdeg(f,a1,a2,a3,a4,a6) (ec_fauto(f,a1,a2,a3,a4,a6) (u,r,s,t)) =
            1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FFIELD_BASICS) THEN
  MP_TAC(SPEC_ALL EC_FKAPPA) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM o
    check ((=) `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)` o rand o concl)) THEN
  FIND_ASSUM (fun hth -> FIND_ASSUM (fun fth ->
    ASSUME_TAC(BETA_RULE(MATCH_MP RING_HOMOMORPHISM_POW hth)) THEN
    ASSUME_TAC(BETA_RULE(MATCH_MP FIELD_HOMOMORPHISM_INV (CONJ fth hth))))
    `field(f:A ring)`)
   `ring_homomorphism(f,ec_ffield(f,a1,a2,a3,a4,a6))
     (\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c))` THEN
  REWRITE_TAC[ec_fdeg; ec_fauto; ec_generic; ec_cov_point; ec_height] THEN
  SUBGOAL_THEN
   `ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) =
    ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_var f one)`
  SUBST1_TAC THENL [REWRITE_TAC[ec_fpoly; ec_X]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv f (ring_pow f u 2) IN ring_carrier f /\
    ~(ring_inv f (ring_pow f u 2) = ring_0 (f:A ring))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RING_INV; RING_POW; FIELD_INV_EQ_0; FIELD_POW_EQ_0];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_div (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
     (ring_sub (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_var f one))
       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r)))
     (ring_pow (ec_ffield(f,a1,a2,a3,a4,a6))
       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u)) 2) =
    ec_fpoly(f,a1,a2,a3,a4,a6)
     (ring_mul (poly_ring f (:1))
       (poly_const f (ring_inv f (ring_pow f u 2)))
       (ring_sub (poly_ring f (:1)) (poly_var f one) (poly_const f r)))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_MUL; RING_HOMOMORPHISM_SUB; POLY_CONST;
     POLY_VAR_UNIV; RING_SUB; RING_POW; ring_div; RING_MUL_SYM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RATFUN_HEIGHT_POLY; POLY_CONST; RING_MUL; RING_SUB;
    POLY_VAR_UNIV; POLY_DEG_CONST_MUL; POLY_RING_CLAUSES; POLY_DEG_X_MINUS_A;
    FIELD_IMP_NONTRIVIAL_RING]);;

(* ------------------------------------------------------------------------- *)
(* Composition with an automorphism and the automorphisms as endomorphisms.  *)
(* ------------------------------------------------------------------------- *)

let EC_FCOMP_AUTO = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) /\
        (q = NONE \/
         ec_fodd(f,a1,a2,a3,a4,a6) q /\ ~(ec_fdeg(f,a1,a2,a3,a4,a6) q = 0))
        ==> ec_fcomp(f,a1,a2,a3,a4,a6)
              (ec_fauto(f,a1,a2,a3,a4,a6) (u,r,s,t)) q =
            ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
             (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
              ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
              ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
              ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) q`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[ec_fcomp; ec_cov_point]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                 `ec_fpoly(f:A ring,a1,a2,a3,a4,a6)`; `q:(ecL#ecL)option`]
    EC_HEIGHT_POS) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ec_fdeg]) THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= n <=> ~(n = 0)`; LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPEC_ALL EC_FODD_SUBST_RING) THEN
  MP_TAC(SPEC_ALL EC_FODD_SUBST) THEN
  ASM_SMT_TAC[ec_generic; ec_map; IN_EC_AUT; IN_EC_COVS; EC_FFIELD_BASICS;
    EC_GENERIC_ODD; ec_fcurve; ec_curve; ec_fcomp; ec_fauto;
    SAU_EC_MAP_COV_POINT; EC_FCOEFF_IN]);;

let EC_FENDO_AUTO = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6)
        ==> ec_fendo(f,a1,a2,a3,a4,a6)
              (ec_fauto(f,a1,a2,a3,a4,a6) (u,r,s,t)) /\
            ec_fdeg(f,a1,a2,a3,a4,a6)
              (ec_fauto(f,a1,a2,a3,a4,a6) (u,r,s,t)) = 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL IN_EC_AUT) THEN
  ASM_REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC SAU_FAUTO_DEG THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPEC_ALL SAU_FAUTO_COV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o MATCH_MP GROUP_ISOMORPHISM_IMP_HOMOMORPHISM o
    CONJUNCT2) THEN
  MP_TAC(SPEC_ALL EC_FODD_SUBGROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ec_fendo] THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL EC_FCONJ) THEN
    MP_TAC(SPEC_ALL EC_FFIELD_BASICS) THEN
    MP_TAC(SPEC_ALL EC_GENERIC_ODD) THEN
    ASM_REWRITE_TAC[ec_fcurve; ec_generic; ec_curve] THEN
    DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
    REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[ec_fodd; ec_fauto] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ec_fodd] o
      check ((=) `ec_generic(f:A ring,a1,a2,a3,a4,a6)` o rand o concl)) THEN
    CONJ_TAC THENL
     [ASM_MESON_TAC[GROUP_HOMOMORPHISM_IN_CARRIER; IN];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ec_cov_point (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
        ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
       (ec_map (ec_fconj(f,a1,a2,a3,a4,a6))
               (ec_generic(f,a1,a2,a3,a4,a6)))` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ec_generic; ec_map] THEN
      MP_TAC(ISPECL [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_fconj(f:A ring,a1,a2,a3,a4,a6)`;
                     `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f u)`;
                     `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f r)`;
                     `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f s)`;
                     `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f t)`;
                     `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_X f)`;
                     `ec_fembed(f:A ring,a1,a2,a3,a4,a6) (ec_Y f)`]
        SAU_EC_MAP_COV_POINT) THEN
      ASM_SIMP_TAC[EC_FCOEFF_IN;
                   RING_MONOMORPHISM_IMP_HOMOMORPHISM; POLY_CONST];
      ASM_SMT_TAC[GROUP_HOMOMORPHISM_INV]];
    ALL_TAC] THEN
  ASM_SMT_TAC[EC_FCOMP_AUTO; GROUP_HOMOMORPHISM_MUL; ec_fodd]);;

(* ------------------------------------------------------------------------- *)
(* Square root of -1: [i](x,y) = (-x,i y) on y^2 = x^3 + a x.                *)
(* ------------------------------------------------------------------------- *)

let SAU_SQRT_MINUS1_NZ = prove
 (`!f i:A.
        field f /\ i IN ring_carrier f /\
        ring_pow f i 2 = ring_neg f (ring_1 f)
        ==> ~(i = ring_0 f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL FIELD_NONTRIVIAL) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ring_pow f i 2 = ring_neg f (ring_1 (f:A ring))` THEN
  ASM_REWRITE_TAC[] THEN RING_TAC);;

let SAU_COV_POINT_I = prove
 (`!f i x y:A.
        field f /\ i IN ring_carrier f /\
        ring_pow f i 2 = ring_neg f (ring_1 f) /\
        x IN ring_carrier f /\ y IN ring_carrier f
        ==> ec_cov_point f (i,ring_0 f,ring_0 f,ring_0 f) (SOME(x,y)) =
            SOME(ring_neg f x,ring_mul f i y)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ec_cov_point; option_INJ; PAIR_EQ] THEN
  CONJ_TAC THEN FIELD_TAC);;

let SAU_DISC_A = prove
 (`!f a:A.
        field f /\ ~(ring_char f = 2) /\
        a IN ring_carrier f /\ ~(a = ring_0 f)
        ==> ~(ec_disc(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f) = ring_0 f)`,
  REWRITE_TAC[FIELD_CHAR_NOT2] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ec_disc(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f) =
    ring_neg f (ring_mul f (ring_pow f (ring_of_num f 2) 6)
                           (ring_pow f a 3)):A`
  SUBST1_TAC THENL
   [REWRITE_TAC[ec_disc; ec_b2; ec_b4; ec_b6; ec_b8] THEN RING_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_NEG_EQ_0; RING_MUL; RING_POW; RING_OF_NUM;
               INTEGRAL_DOMAIN_MUL_EQ_0; INTEGRAL_DOMAIN_POW_EQ_0;
               FIELD_IMP_INTEGRAL_DOMAIN; RING_OF_NUM_EQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Endomorphisms commuting with a square root of -k.                         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Integer arithmetic.                                                       *)
(* ------------------------------------------------------------------------- *)

let SEN_INT_SQUARE_FOUR = prove
 (`!t m:int. t pow 2 = &4 * m ==> ?c. m = c pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t:int`; `2`] INT_2_DIVIDES_POW) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[int_divides] THEN EXISTS_TAC `&2 * m:int` THEN INT_ARITH_TAC;
    REWRITE_TAC[int_divides] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:int` SUBST_ALL_TAC) THEN
    EXISTS_TAC `c:int` THEN POP_ASSUM MP_TAC THEN INT_ARITH_TAC]);;

let SEN_INT_CM_ARITH = prove
 (`!m d t:int.
        &0 <= m /\ &0 <= d /\ m pow 2 = d pow 2 /\
        d * t pow 2 = (m + d) pow 2
        ==> ?c. m = c pow 2`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `d:int = m` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[INT_POW_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `m:int = &0 \/ t pow 2 = &4 * m` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
    CONV_TAC INT_RING;
    ASM_SMT_TAC[SEN_INT_SQUARE_FOUR]]);;

(* ------------------------------------------------------------------------- *)
(* Group algebra.                                                            *)
(* ------------------------------------------------------------------------- *)

let SEN_ABELIAN_ZPOW2_LIN = prove
 (`!G (x:A) y a b c d m n.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G
              (group_zpow G (group_mul G (group_zpow G x a) (group_zpow G y b))
                          m)
              (group_zpow G (group_mul G (group_zpow G x c) (group_zpow G y d))
                          n) =
            group_mul G (group_zpow G x (a * m + c * n))
                        (group_zpow G y (b * m + d * n))`,
  ASM_SMT_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW; GROUP_ZPOW_MUL;
    GROUP_ZPOW_ADD; ABELIAN_GROUP_MUL_MUL_SWAP]);;

let SEN_GROUP_MUL_ZPOW_SHIFT = prove
 (`!G (x:A) y m n.
        x IN group_carrier G /\ y IN group_carrier G /\
        group_mul G x (group_zpow G y (--n)) = group_zpow G y m
        ==> x = group_zpow G y (m + n)`,
  ASM_SMT_TAC[GROUP_ZPOW_ADD; GROUP_MUL_ASSOC; GROUP_ZPOW; INT_ADD_LINV;
    GROUP_ZPOW_0; GROUP_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Compositions with combinations a p + b of an endomorphism p and 1.        *)
(* ------------------------------------------------------------------------- *)

let SEN_COMB_LEFT = prove
 (`!f a1 a2 a3 a4 a6:A p q a b.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p /\ ec_fendo(f,a1,a2,a3,a4,a6) q
        ==> ec_fcomp(f,a1,a2,a3,a4,a6)
              (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p a)
                (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                            (ec_generic(f,a1,a2,a3,a4,a6)) b)) q =
            group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 (ec_fcomp(f,a1,a2,a3,a4,a6) p q) a)
              (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) q b)`,
  ASM_SMT_TAC[EC_FENDO_ADMISSIBLE; EC_FCOMP_LEFT; EC_FCOMP_GENERIC;
    ECFDUAL_BASICS; GROUP_ZPOW]);;

let SEN_COMB_RIGHT = prove
 (`!f a1 a2 a3 a4 a6:A p q a b.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p /\ ec_fendo(f,a1,a2,a3,a4,a6) q
        ==> ec_fcomp(f,a1,a2,a3,a4,a6) q
              (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p a)
                (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                            (ec_generic(f,a1,a2,a3,a4,a6)) b)) =
            group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 (ec_fcomp(f,a1,a2,a3,a4,a6) q p) a)
              (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) q b)`,
  ASM_SMT_TAC[EC_FENDO_GROUP; EC_FENDO_FCOMP_HOM; EC_FCOMP_GENERIC;
    EC_FENDO_CARRIER]);;

let SEN_COMB_FCOMP = prove
 (`!f a1 a2 a3 a4 a6:A p a b c d.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p
        ==> ec_fcomp(f,a1,a2,a3,a4,a6)
              (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p a)
                (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                            (ec_generic(f,a1,a2,a3,a4,a6)) b))
              (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p c)
                (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                            (ec_generic(f,a1,a2,a3,a4,a6)) d)) =
            group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p
                 (ec_ftrace(f,a1,a2,a3,a4,a6) p * a * c + a * d + b * c))
              (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 (ec_generic(f,a1,a2,a3,a4,a6))
                 (b * d - &(ec_fdeg(f,a1,a2,a3,a4,a6) p) * a * c))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FENDO_GROUP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SEN_COMB_LEFT; SEN_COMB_RIGHT; EC_FENDO_CHAR_EQ] THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
     `p:(ecL#ecL)option`; `p:(ecL#ecL)option`] EC_FENDO_CARRIER) THEN
  MP_TAC(SPEC_ALL ECFDUAL_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ABELIAN_GROUP_ZPOW2_SUBST; SEN_ABELIAN_ZPOW2_LIN] THEN
  BINOP_TAC THEN AP_TERM_TAC THEN CONV_TAC INT_RING);;

let SEN_FCOMP_SQUARE_COMM = prove
 (`!f a1 a2 a3 a4 a6:A p q.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p /\ ec_fendo(f,a1,a2,a3,a4,a6) q /\
        ec_fcomp(f,a1,a2,a3,a4,a6) p q = ec_fcomp(f,a1,a2,a3,a4,a6) q p
        ==> ec_fcomp(f,a1,a2,a3,a4,a6) (ec_fcomp(f,a1,a2,a3,a4,a6) p q)
                                       (ec_fcomp(f,a1,a2,a3,a4,a6) p q) =
            ec_fcomp(f,a1,a2,a3,a4,a6) (ec_fcomp(f,a1,a2,a3,a4,a6) p p)
                                       (ec_fcomp(f,a1,a2,a3,a4,a6) q q)`,
  ASM_SMT_TAC[ECFDUAL_ENDO; EC_FENDO_FCOMP; EC_FCOMP_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* An endomorphism whose square is m >= 0 forces m to be a square.           *)
(* ------------------------------------------------------------------------- *)

let SEN_FENDO_SQRT_SQUARE = prove
 (`!f a1 a2 a3 a4 a6:A g m.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) g /\
        ec_fcomp(f,a1,a2,a3,a4,a6) g g =
        group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                   (ec_generic(f,a1,a2,a3,a4,a6)) m /\
        &0 <= m
        ==> ?c. m = c pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `g:(ecL#ecL)option`] EC_FENDO_CHAR_EQ) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(LABEL_TAC "ch" o SYM) THEN
  SUBGOAL_THEN
   `(m:int) pow 2 = &(ec_fdeg(f:A ring,a1,a2,a3,a4,a6) g) pow 2`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[EC_FENDO_DEG_FORM; EC_FDEG_GENERIC_ZPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&(ec_fdeg(f:A ring,a1,a2,a3,a4,a6) g) *
    ec_ftrace(f,a1,a2,a3,a4,a6) g pow 2 =
    (m + &(ec_fdeg(f,a1,a2,a3,a4,a6) g)) pow 2`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `g:(ecL#ecL)option`;
                   `ec_ftrace(f:A ring,a1,a2,a3,a4,a6) g`; `&0:int`]
      EC_FENDO_DEG_FORM) THEN
    ASM_SIMP_TAC[GROUP_ZPOW_0; GROUP_MUL_RID; GROUP_ZPOW;
      EC_FENDO_CARRIER] THEN
    MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                   `(m:int) + &(ec_fdeg(f:A ring,a1,a2,a3,a4,a6) g)`]
      EC_FDEG_GENERIC_ZPOW) THEN
    ASM_SMT_TAC[ECFDUAL_BASICS; SEN_GROUP_MUL_ZPOW_SHIFT; GROUP_ZPOW;
      EC_FENDO_CARRIER];
    ALL_TAC] THEN
  ASM_SMT_TAC[SEN_INT_CM_ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The square lemma: gamma = (2 p - t) o q squares to k (4 d - t^2).         *)
(* ------------------------------------------------------------------------- *)

let SEN_CM_GAMMA = prove
 (`!f a1 a2 a3 a4 a6:A p q k.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p /\ ec_fendo(f,a1,a2,a3,a4,a6) q /\
        ec_fcomp(f,a1,a2,a3,a4,a6) p q = ec_fcomp(f,a1,a2,a3,a4,a6) q p /\
        ec_fcomp(f,a1,a2,a3,a4,a6) q q =
        group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                   (ec_generic(f,a1,a2,a3,a4,a6)) (--k)
        ==> ?g. ec_fendo(f,a1,a2,a3,a4,a6) g /\
                ec_fcomp(f,a1,a2,a3,a4,a6) g g =
                group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                  (ec_generic(f,a1,a2,a3,a4,a6))
                  (k * (&4 * &(ec_fdeg(f,a1,a2,a3,a4,a6) p) -
                        ec_ftrace(f,a1,a2,a3,a4,a6) p pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `?b. ec_fendo(f:A ring,a1,a2,a3,a4,a6) b /\
        ec_fcomp(f,a1,a2,a3,a4,a6) b q = ec_fcomp(f,a1,a2,a3,a4,a6) q b /\
        ec_fcomp(f,a1,a2,a3,a4,a6) b b =
        group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p (&0))
          (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
             (ec_generic(f,a1,a2,a3,a4,a6))
             (ec_ftrace(f,a1,a2,a3,a4,a6) p pow 2 -
              &4 * &(ec_fdeg(f,a1,a2,a3,a4,a6) p)))`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC
     `group_mul (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6)))
        (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) p (&2))
        (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
           (ec_generic(f,a1,a2,a3,a4,a6))
           (--(ec_ftrace(f,a1,a2,a3,a4,a6) p)))` THEN
    ASM_SMT_TAC[SEN_COMB_LEFT; SEN_COMB_RIGHT; SEN_COMB_FCOMP; EC_FENDO_GROUP];
    ALL_TAC] THEN
  EXISTS_TAC `ec_fcomp(f:A ring,a1,a2,a3,a4,a6) b q` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[EC_FENDO_FCOMP]; ALL_TAC] THEN
  ASM_SIMP_TAC[SEN_FCOMP_SQUARE_COMM; EC_FENDO_GROUP; SEN_COMB_LEFT] THEN
  ASM_SMT_TAC[GROUP_ZPOW_0; GROUP_MUL_LID; GROUP_ZPOW; GROUP_ZPOW_MUL;
    ECFDUAL_BASICS]);;

let EC_FENDO_CM_SQUARE = prove
 (`!f a1 a2 a3 a4 a6:A p q k.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_fendo(f,a1,a2,a3,a4,a6) p /\ ec_fendo(f,a1,a2,a3,a4,a6) q /\
        ec_fcomp(f,a1,a2,a3,a4,a6) p q = ec_fcomp(f,a1,a2,a3,a4,a6) q p /\
        ec_fcomp(f,a1,a2,a3,a4,a6) q q =
        group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                   (ec_generic(f,a1,a2,a3,a4,a6)) (--(&k))
        ==> ?c. &k * (&4 * &(ec_fdeg(f,a1,a2,a3,a4,a6) p) -
                      ec_ftrace(f,a1,a2,a3,a4,a6) p pow 2) = c pow 2`,
  ASM_SMT_TAC[SEN_CM_GAMMA; SEN_FENDO_SQRT_SQUARE; INT_LE_MUL;
    EC_FTRACE_BOUND]);;

(* ------------------------------------------------------------------------- *)
(* The number of points of y^2 = x^3 + a x over a finite field in which -1   *)
(* is not a square.                                                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Square roots in a finite field with a nonsquare l.                        *)
(* ------------------------------------------------------------------------- *)

let SWE_SQUARE_OR_NONSQUARE = prove
 (`!f l c:A.
        field f /\ FINITE(ring_carrier f) /\ l IN ring_carrier f /\
        (!y. y IN ring_carrier f ==> ~(ring_pow f y 2 = l)) /\
        c IN ring_carrier f
        ==> ?y. y IN ring_carrier f /\
                (ring_pow f y 2 = c \/ ring_pow f y 2 = ring_mul f l c)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `c:A = ring_0 f` THENL
   [EXISTS_TAC `ring_0 f:A` THEN
    ASM_REWRITE_TAC[RING_0; RING_POW_ZERO; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(l:A = ring_0 f)` ASSUME_TAC THENL
   [ASM_SMT_TAC[RING_POW_ZERO];
    ALL_TAC] THEN
  MP_TAC(ISPEC `f:A ring` FINITE_INTEGRAL_DOMAIN_CYCLIC) THEN
  ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `c:A`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:A`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  ASM_CASES_TAC `EVEN k` THENL
   [ASM_SMT_TAC[EVEN_EXISTS; RING_POW; RING_POW_POW];
    ALL_TAC] THEN
  ASM_CASES_TAC `EVEN m` THENL
   [ASM_SMT_TAC[EVEN_EXISTS; RING_POW; RING_POW_POW];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_EVEN; ODD_EXISTS]) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `b:num` SUBST_ALL_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:num` SUBST_ALL_TAC) THEN
  EXISTS_TAC `ring_pow f g (a + b + 1):A` THEN
  ASM_SMT_TAC[RING_POW; RING_POW_POW; RING_POW_ADD]);;

let SWE_CARD_SQRT_ZERO = prove
 (`!f:A ring.
        field f
        ==> CARD {y | y IN ring_carrier f /\ ring_pow f y 2 = ring_0 f} = 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier f /\ ring_pow f y 2 = ring_0 f} = {ring_0 f:A}`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN; RING_0];
    REWRITE_TAC[CARD_SING]]);;

let SWE_CARD_SQRT_SQUARE = prove
 (`!f y0:A.
        field f /\ ~(ring_of_num f 2 = ring_0 f) /\
        y0 IN ring_carrier f /\ ~(y0 = ring_0 f)
        ==> CARD {y | y IN ring_carrier f /\
                      ring_pow f y 2 = ring_pow f y0 2} = 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{y | y IN ring_carrier f /\ ring_pow f y 2 = ring_pow f y0 2} =
    {y0:A, ring_neg f y0}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    X_GEN_TAC `y:A` THEN EQ_TAC THENL
     [STRIP_TAC THEN MP_TAC(ISPECL [`f:A ring`; `y:A`; `y0:A`]
        (INTEGRAL_DOMAIN_RULE
          `!r y y0:A. integral_domain r /\ y IN ring_carrier r /\
                      y0 IN ring_carrier r
                      ==> (ring_pow r y 2 = ring_pow r y0 2 <=>
                           y = y0 \/ y = ring_neg r y0)`)) THEN
      ASM_SIMP_TAC[FIELD_IMP_INTEGRAL_DOMAIN];
      STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_POW_NEG; ARITH_EVEN]];
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
      NOT_IN_EMPTY] THEN
    COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_RULE
     `integral_domain r /\ ~(ring_of_num r 2 = ring_0 r) /\
      (y:A) IN ring_carrier r /\ y = ring_neg r y ==> y = ring_0 r`]]);;

let SWE_NONSQUARE_MUL_SQUARE = prove
 (`!f l y0:A.
        field f /\ l IN ring_carrier f /\
        (!y. y IN ring_carrier f ==> ~(ring_pow f y 2 = l)) /\
        y0 IN ring_carrier f /\ ~(y0 = ring_0 f)
        ==> !y. y IN ring_carrier f
                ==> ~(ring_pow f y 2 = ring_mul f l (ring_pow f y0 2))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ring_div f y y0:A`) THEN
  ASM_SIMP_TAC[RING_DIV] THEN FIELD_TAC);;

let SWE_CARD_EQ_EMPTY = prove
 (`!s:A->bool. s = {} ==> CARD s = 0`,
  SIMP_TAC[CARD_CLAUSES]);;

let FINITE_FIELD_NONSQUARE_ROOTS = prove
 (`!(f:A ring) l c.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_char f = 2) /\
        l IN ring_carrier f /\
        (!y. y IN ring_carrier f ==> ~(ring_pow f y 2 = l)) /\
        c IN ring_carrier f
        ==> CARD {y | y IN ring_carrier f /\ ring_pow f y 2 = c} +
            CARD {y | y IN ring_carrier f /\
                      ring_pow f y 2 = ring_mul f l c} = 2`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `c:A = ring_0 f` THENL
   [ASM_SIMP_TAC[RING_MUL_RZERO; SWE_CARD_SQRT_ZERO] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL SWE_SQUARE_OR_NONSQUARE) THEN
  ASM_SMT_TAC[RING_POW_ZERO; SWE_CARD_SQRT_SQUARE; SWE_CARD_EQ_EMPTY;
    SWE_NONSQUARE_MUL_SQUARE; INTEGRAL_DOMAIN_MUL_EQ_0;
    FIELD_IMP_INTEGRAL_DOMAIN; FIELD_TWO_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Squares in a finite field where -1 is not a square, and the point count.  *)
(* ------------------------------------------------------------------------- *)

let SPA_NEG1_NONSQUARE = prove
 (`!f:A ring.
        field f /\ FINITE(ring_carrier f) /\ ~(ring_of_num f 2 = ring_0 f) /\
        (CARD(ring_carrier f) == 3) (mod 4)
        ==> !y. y IN ring_carrier f
                ==> ~(ring_pow f y 2 = ring_neg f (ring_1 f))`,
  GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:A` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k. CARD(ring_carrier(f:A ring)) = 2 * (2 * k + 1) + 1`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `CARD(ring_carrier(f:A ring)) DIV 4` THEN
    ASM_SMT_TAC[CONG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `y:A`] FINITE_FIELD_POW_CARD) THEN
  ASM_SIMP_TAC[RING_POW_ADD; GSYM RING_POW_POW; RING_POW_NEG; RING_1;
               RING_POW_ONE; EVEN_ADD; EVEN_MULT; ARITH_EVEN; RING_POW_1] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `y:A = ring_0 f` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[FIELD_IMP_INTEGRAL_DOMAIN; INTEGRAL_DOMAIN_RULE
     `integral_domain r /\ ~(ring_of_num r 2 = ring_0 r) /\
      (y:A) IN ring_carrier r /\ ring_mul r (ring_neg r (ring_1 r)) y = y
      ==> y = ring_0 r`];
    ASM_SMT_TAC[RING_POW_ZERO; RING_NEG_EQ_0; RING_1;
      FIELD_NONTRIVIAL]]);;

let SPA_NSUM_INVOLUTION = prove
 (`!s (h:A->A) (n:A->num).
        FINITE s /\
        (!x. x IN s ==> h x IN s /\ h(h x) = x /\ n x + n(h x) = 2)
        ==> nsum s n = CARD s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `nsum s (\x. n x + n((h:A->A) x)) = nsum s (\x:A. 2)`
  MP_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NSUM_ADD; NSUM_CONST] THEN
  SUBGOAL_THEN `nsum s (\x. n((h:A->A) x)) = nsum s n` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NSUM_EQ_GENERAL_INVERSES THEN
    MAP_EVERY EXISTS_TAC [`h:A->A`; `h:A->A`] THEN ASM_SIMP_TAC[];
    ARITH_TAC]);;

let SPA_EC_CARD_X3_AX = prove
 (`!f a:A.
        field f /\ FINITE(ring_carrier f) /\
        (!y. y IN ring_carrier f
             ==> ~(ring_pow f y 2 = ring_neg f (ring_1 f))) /\
        a IN ring_carrier f
        ==> CARD(ec_curve(f,ring_0 f,ring_0 f,ring_0 f,a,ring_0 f)) =
            CARD(ring_carrier f) + 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ring_char(f:A ring) = 2)` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `ring_1 f:A`) THEN
    MP_TAC(ISPECL [`f:A ring`; `2`] RING_OF_NUM_EQ_0) THEN
    ASM_REWRITE_TAC[DIVIDES_REFL; RING_1; RING_POW_ONE] THEN RING_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_0 f:A`; `ring_0 f:A`; `ring_0 f:A`;
                 `a:A`; `ring_0 f:A`] EC_CARD_FIBRES) THEN
  ASM_REWRITE_TAC[RING_0] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[EQ_ADD_RCANCEL] THEN
  MATCH_MP_TAC SPA_NSUM_INVOLUTION THEN EXISTS_TAC `ring_neg f:A->A` THEN
  ASM_SIMP_TAC[RING_NEG; RING_NEG_NEG] THEN
  X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `ring_neg f (ring_1 f):A`;
     `ring_add f (ring_pow f x 3) (ring_mul f a x):A`]
    FINITE_FIELD_NONSQUARE_ROOTS) THEN
  ASM_SIMP_TAC[RING_ADD; RING_POW; RING_MUL; RING_NEG; RING_1] THEN
  MATCH_MP_TAC(ARITH_RULE
   `!a b c d:num. a = c /\ b = d ==> c + d = 2 ==> a + b = 2`) THEN
  CONJ_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `y:A` THEN
  ASM_CASES_TAC `(y:A) IN ring_carrier f` THEN ASM_REWRITE_TAC[] THEN
  BINOP_TAC THEN RING_TAC);;

(* ------------------------------------------------------------------------- *)
(* The fourth power in a group, and 2 (x,0) = O on y^2 = x^3 + a x.          *)
(* ------------------------------------------------------------------------- *)

let SPA_GROUP_POW_4 = prove
 (`!G x:A. x IN group_carrier G
           ==> group_pow G x 4 =
               group_mul G (group_mul G x x) (group_mul G x x)`,
  ASM_SMT_TAC[GROUP_POW_MUL; GROUP_POW_2; GROUP_MUL]);;

let SPA_EC_ADD_TWO_TORSION = prove
 (`!f a4 x:A.
        x IN ring_carrier f
        ==> ec_add(f,ring_0 f,ring_0 f,ring_0 f,a4,ring_0 f)
             (SOME(x,ring_0 f)) (SOME(x,ring_0 f)) = NONE`,
  SIMP_TAC[EC_ADD_EQ_NONE; RING_MUL_LZERO; RING_ADD_LZERO; RING_0]);;

(* ------------------------------------------------------------------------- *)
(* If 4 divides t^2 + c^2 then t and c are even.                             *)
(* ------------------------------------------------------------------------- *)

let SPA_SQ_MOD4 = prove
 (`!t c:int.
        &0 <= t /\ t < &4 /\ &0 <= c /\ c < &4
        ==> (t pow 2 + c pow 2) rem &4 = &0
            ==> t rem &2 = &0 /\ c rem &2 = &0`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; GSYM INT_FORALL_POS;
              INT_OF_NUM_LT] THEN
  CONV_TAC(DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC INT_REDUCE_CONV);;

let SPA_EVEN_SQUARES = prove
 (`!t c:int. &4 divides (t pow 2 + c pow 2) ==> &2 divides t /\ &2 divides c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_REM_EQ_0] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t rem &4`; `c rem &4`] SPA_SQ_MOD4) THEN
  SIMP_TAC[INT_REM_POS; INT_LT_REM;
           INT_ARITH `~(&4:int = &0) /\ &0:int < &4`] THEN
  SUBGOAL_THEN `!x:int. (x rem &4) rem &2 = x rem &2`
   (fun th -> REWRITE_TAC[th])
  THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`x:int`; `&2:int`; `&2:int`]
      (CONJUNCT1 INT_REM_REM_MUL)) THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_RED_CONV) THEN SIMP_TAC[];
    DISCH_THEN MATCH_MP_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV INT_REM_DOWN_CONV) THEN ASM_REWRITE_TAC[]]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_gauss_iface;;
type_invention_error := ellport_gauss_tie;;
