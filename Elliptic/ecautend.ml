(* ========================================================================= *)
(* Automorphisms of an elliptic curve and the endomorphisms [m] + [n] c.     *)
(*                                                                           *)
(* Let c be an automorphism of E, that is a change of variables (u,r,s,t)    *)
(* that fixes E. It is a homomorphism of the group of points                 *)
(* (EC_AUT_POINT_HOM), and so is b = [m] + [n] c (EC_AUT_GROUP_LINCOMB_HOM,  *)
(* in any abelian group). With constant coefficients c is also an            *)
(* automorphism of E over its function field and a homomorphism of the       *)
(* points there (EC_AUT_FCURVE, EC_AUT_FPOINT_HOM). The points c(xi) and     *)
(* c(c(xi)) over the function field (xi the generic point) are defined at    *)
(* every affine point P of E, with the values c(P) and c(c(P))               *)
(* (EC_AUT_FSPEC), and the point [m] xi + [n] c(xi) specializes to           *)
(* [m] P + [n] c(P) at all but finitely many affine points P                 *)
(* (EC_AUT_COMBINATION_SPEC_FINITE).                                         *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 71 theorems of this file are kept.   *)

needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/isogkernel.ml";;
needs "Elliptic/veluquot.ml";;

let ecautend_saved_interface = !the_interface;;
let ecautend_saved_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A change of variables commutes with a monomorphism of fields; so an       *)
(* automorphism of E is one of E over its function field.                    *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_FCURVE = prove
 (`!f a1 a2 a3 a4 a6:A u r s t.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6)
        ==> (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
             ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)) IN
            ec_aut(ec_fcurve(f,a1,a2,a3,a4,a6))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_AUT; IN_EC_COVS; ec_fcurve] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC_ALL ECFTRANS_KAPPA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL
   [`f:A ring`; `ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
    `\c. ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f c)`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `u:A`; `r:A`; `s:A`; `t:A`;
    `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] EC_COV_MONOMORPHIC_IMAGE) THEN
  ASM_SIMP_TAC[IN_EC_COVS]);;

let EC_AUT_FPOINT_HOM = prove
 (`!f a1 a2 a3 a4 a6:A u r s t.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6)
        ==> group_homomorphism
              (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)),
               ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t)))`,
  ASM_SMT_TAC[EC_AUT_FCURVE; ec_fcurve; IN_EC_AUT; IN_EC_COVS;
    EC_FFIELD_BASICS; ECFTRANS_KAPPA; EC_COV_GROUP_ISOMORPHISM;
    GROUP_ISOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* An automorphism of E is a homomorphism of the group of points.            *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_POINT_HOM = prove
 (`!f a1 a2 a3 a4 a6:A u r s t.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6)
        ==> group_homomorphism
              (ec_group(f,a1,a2,a3,a4,a6),ec_group(f,a1,a2,a3,a4,a6))
              (ec_cov_point f (u,r,s,t))`,
  ASM_SMT_TAC[IN_EC_AUT; IN_EC_COVS; EC_COV_GROUP_ISOMORPHISM;
    GROUP_ISOMORPHISM_IMP_HOMOMORPHISM]);;

(* ------------------------------------------------------------------------- *)
(* The points c(xi) and c(c(xi)) over the function field are defined at      *)
(* every affine point P of E, with the values c(P) and c(c(P)).              *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_FSPEC = prove
 (`!f a1 a2 a3 a4 a6:A u r s t x0 y0.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        u IN ring_carrier f /\ ~(u = ring_0 f) /\ r IN ring_carrier f /\
        s IN ring_carrier f /\ t IN ring_carrier f /\
        ec_curve(f,a1,a2,a3,a4,a6) (SOME(x0,y0))
        ==> ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_generic(f,a1,a2,a3,a4,a6))) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_generic(f,a1,a2,a3,a4,a6))) =
            ec_cov_point f (u,r,s,t) (SOME(x0,y0)) /\
            ec_fdef(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                   ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                   ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                   ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                  (ec_generic(f,a1,a2,a3,a4,a6)))) /\
            ec_fspec(f,a1,a2,a3,a4,a6) (x0,y0)
              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                  (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                   ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                   ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                   ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                  (ec_generic(f,a1,a2,a3,a4,a6)))) =
            ec_cov_point f (u,r,s,t)
              (ec_cov_point f (u,r,s,t) (SOME(x0,y0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `~(ring_pow f (u:A) 2 = ring_0 f) /\ ~(ring_pow f u 3 = ring_0 f)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INTEGRAL_DOMAIN_POW_EQ_0; FIELD_IMP_INTEGRAL_DOMAIN];
    ALL_TAC] THEN
  REWRITE_TAC[ec_generic; ec_cov_point; ec_fdef; ec_fspec] THEN
  EC_FVAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The endomorphism b = [m] + [n] c of the group of points.                  *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_GROUP_LINCOMB_HOM = prove
 (`!G (c:A->A) u v.
        abelian_group G /\ group_homomorphism(G,G) c
        ==> group_homomorphism(G,G)
              (\x. group_mul G (group_zpow G x u) (group_zpow G (c x) v))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN group_carrier G ==> (c:A->A) x IN group_carrier G`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [group_homomorphism]) THEN
    SIMP_TAC[SUBSET; FORALL_IN_IMAGE];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_HOMOMORPHISM; SUBSET; FORALL_IN_IMAGE] THEN
  ASM_SMT_TAC[GROUP_MUL; GROUP_ZPOW; GROUP_HOMOMORPHISM_MUL;
    ABELIAN_GROUP_MUL_ZPOW; ABELIAN_GROUP_MUL_MUL_SWAP]);;

(* ------------------------------------------------------------------------- *)
(* The point [m] xi + [n] c(xi) specializes to [m] P + [n] c(P) at all but   *)
(* finitely many affine points P.                                            *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_COMBINATION_SPEC_FINITE = prove
 (`!f a1 a2 a3 a4 a6:A u r s t m n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6)
        ==> FINITE
             {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                      ~(ec_fdef(f,a1,a2,a3,a4,a6) (x,y)
                         (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                           (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_generic(f,a1,a2,a3,a4,a6)) m)
                           (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                                (ec_generic(f,a1,a2,a3,a4,a6))) n)) /\
                        ec_fspec(f,a1,a2,a3,a4,a6) (x,y)
                         (group_mul (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                           (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_generic(f,a1,a2,a3,a4,a6)) m)
                           (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_cov_point (ec_ffield(f,a1,a2,a3,a4,a6))
                                (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
                                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
                                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
                                 ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
                                (ec_generic(f,a1,a2,a3,a4,a6))) n)) =
                        ec_add (f,a1,a2,a3,a4,a6)
                          (group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                             (SOME(x,y)) m)
                          (group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                             (ec_cov_point f (u,r,s,t) (SOME(x,y))) n))}`,
  let fl = [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`] in
  let xi = `ec_generic(f:A ring,a1,a2,a3,a4,a6)`
  and gf = `ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`
  and cx =
   `ec_cov_point (ec_ffield(f:A ring,a1,a2,a3,a4,a6))
      (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f u),
       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f r),
       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f s),
       ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f t))
      (ec_generic(f,a1,a2,a3,a4,a6))` in
  let zpx = list_mk_icomb "group_zpow" [gf; xi; `m:int`]
  and zpc = list_mk_icomb "group_zpow" [gf; cx; `n:int`] in
  let onc tm = mk_comb(`ec_curve(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))`,tm) in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[IN_EC_COVS] o CONJUNCT1 o
    GEN_REWRITE_RULE I [IN_EC_AUT]) THEN
  MP_TAC(ISPECL fl EC_FCURVE_GROUP) THEN
  MP_TAC(ISPECL fl VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL (fl @ [`u:A`; `r:A`; `s:A`; `t:A`]) EC_AUT_FPOINT_HOM) THEN
  ASM_REWRITE_TAC[group_homomorphism; SUBSET; FORALL_IN_IMAGE; IN] THEN
  DISCH_THEN(LABEL_TAC "homF" o CONJUNCT1) THEN
  SUBGOAL_THEN (onc xi) ASSUME_TAC THENL
   [ASM_SIMP_TAC[ec_fcurve; ec_generic; EC_GENERIC_POINT]; ALL_TAC] THEN
  SUBGOAL_THEN (onc cx) ASSUME_TAC THENL
   [USE_THEN "homF" MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN (mk_conj(onc zpx,onc zpc)) STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[GROUP_ZPOW; IN];
    ALL_TAC] THEN
  MP_TAC(ISPECL (fl @ [cx; `n:int`]) FRB_FSPEC_ZPOW) THEN
  MP_TAC(ISPECL (fl @ [xi; `m:int`]) FRB_FSPEC_ZPOW) THEN
  MP_TAC(ISPECL (fl @ [zpx; zpc]) EC_FSPEC_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC FRB_FINITE_PAIR_MONO3 THEN
  ASM_SMT_TAC[EC_AUT_FSPEC; EC_FSPEC_GENERIC]);;

the_interface := ecautend_saved_interface;;
type_invention_error := ecautend_saved_tie;;
