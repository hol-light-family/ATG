(* ========================================================================= *)
(* Frobenius on an elliptic curve over a finite field.                       *)
(*                                                                           *)
(* Let E have Delta <> 0 over the finite field F with q elements, and put a  *)
(* = q + 1 - #E(F) (ec_trace). The Frobenius map phi is an endomorphism of   *)
(* degree q and trace a (EC_FENDO_FROB, EC_FDEG_FROB), so the general        *)
(* characteristic equation in ecend.ml applies to it with d = q and t = a.   *)
(* Composition with phi on either side applies the Frobenius map of the      *)
(* function field to the coordinates of the other point (EC_FCOMP_FROB).     *)
(* ========================================================================= *)
(* Pruned for this repository: 8 of the 27 theorems of this file are kept.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/ecend.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecfrob_iface = !the_interface;;
let ellport_ecfrob_tie = !type_invention_error;;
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
(* The trace of Frobenius.                                                   *)
(* ------------------------------------------------------------------------- *)

let ec_trace = define
 `ec_trace(f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        &(CARD(ring_carrier f)) + &1 -
        &(CARD(ec_curve(f,a1,a2,a3,a4,a6))):int`;;

(* ------------------------------------------------------------------------- *)
(* Frobenius as an endomorphism.                                             *)
(* ------------------------------------------------------------------------- *)

let EC_FROB_ODD = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_fodd(f,a1,a2,a3,a4,a6) (ec_generic(f,a1,a2,a3,a4,a6)) /\
            ec_fodd(f,a1,a2,a3,a4,a6)
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                      (ec_generic(f,a1,a2,a3,a4,a6))) /\
            ec_fodd(f,a1,a2,a3,a4,a6)
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                        (ec_generic(f,a1,a2,a3,a4,a6))))`,
  ASM_SMT_TAC[EC_FODD_SUBGROUP; EC_FODD_FROB]);;

let EC_FROB_BASICS = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> abelian_group(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            group_homomorphism(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)),
                               ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                              (ec_map(ec_ffrob(f,a1,a2,a3,a4,a6))) /\
            ec_generic(f,a1,a2,a3,a4,a6) IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                   (ec_generic(f,a1,a2,a3,a4,a6)) IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6))) /\
            ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                      (ec_generic(f,a1,a2,a3,a4,a6))) IN
            group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))`,
  ASM_SMT_TAC[EC_FCURVE_GROUP; EC_FCURVE_MAPS; EC_FROB_ODD; ec_fodd]);;

let EC_FSUBST_FROB = prove
 (`!f a1 a2 a3 a4 a6:A z.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        z IN ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6))
        ==> ec_fsubst(f,a1,a2,a3,a4,a6)
              (ec_ffrob(f,a1,a2,a3,a4,a6)
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)),
               ec_ffrob(f,a1,a2,a3,a4,a6)
                (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f))) z =
            ec_ffrob(f,a1,a2,a3,a4,a6) z`,
  ASM_SIMP_TAC[EC_FFROB; ECFCOMPOSE_GENERIC; ECFCOMPOSE_IMAGE;
    EC_FSUBST_GENERIC]);;

let EC_FCOMP_FROB = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> (!q. q = NONE \/
                 ec_fodd(f,a1,a2,a3,a4,a6) q /\
                 ~(ec_fdeg(f,a1,a2,a3,a4,a6) q = 0)
                 ==> ec_fcomp(f,a1,a2,a3,a4,a6)
                       (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                               (ec_generic(f,a1,a2,a3,a4,a6))) q =
                     ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)) q) /\
            (!p. p IN group_carrier(ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                 ==> ec_fcomp(f,a1,a2,a3,a4,a6) p
                       (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                               (ec_generic(f,a1,a2,a3,a4,a6))) =
                     ec_map (ec_ffrob(f,a1,a2,a3,a4,a6)) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ec_fcomp; ec_map; EC_HEIGHT_POS; ec_fdeg; EC_FROB_BASICS;
     EC_FODD_SUBST];
    X_GEN_TAC `p:(ecL#ecL)option` THEN DISCH_TAC THEN
    REWRITE_TAC[ec_generic; ec_map; ec_fcomp] THEN
    MATCH_MP_TAC EC_MAP_EQ_CURVE THEN
    MAP_EVERY EXISTS_TAC
     [`ec_ffield(f:A ring,a1,a2,a3,a4,a6)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a1)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a2)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a3)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a4)`;
      `ec_fpoly(f:A ring,a1,a2,a3,a4,a6) (poly_const f a6)`] THEN
    ASM_SMT_TAC[EC_FSUBST_FROB; ec_fcurve; IN; EC_FCURVE_GROUP]]);;

let EC_FENDO_FROB = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_fendo(f,a1,a2,a3,a4,a6)
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                      (ec_generic(f,a1,a2,a3,a4,a6)))`,
  ASM_SMT_TAC[ec_fendo; EC_FROB_ODD; EC_FODD_SUBGROUP; EC_FCOMP_FROB;
    EC_FROB_BASICS; GROUP_HOMOMORPHISM_MUL; ec_fodd]);;

let EC_FDEG_FROB = prove
 (`!f a1 a2 a3 a4 a6:A.
        field f /\ FINITE(ring_carrier f) /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> ec_fdeg(f,a1,a2,a3,a4,a6)
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                      (ec_generic(f,a1,a2,a3,a4,a6))) =
            CARD(ring_carrier f) /\
            ec_ftrace(f,a1,a2,a3,a4,a6)
              (ec_map (ec_ffrob(f,a1,a2,a3,a4,a6))
                      (ec_generic(f,a1,a2,a3,a4,a6))) =
            ec_trace(f,a1,a2,a3,a4,a6)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EC_FROB_BASICS) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`;
                 `&1:int`; `&0:int`; `&0:int`; `&1:int`]
    EC_FROB_COMB_PARALLELOGRAM) THEN
  ASM_SMT_TAC[EC_HASSE_LOCAL_COUNT; EC_FROB_COMB_BASIS; ec_frob_comb;
    GROUP_ZPOW_1; GROUP_ZPOW_0; GROUP_MUL_RID; ec_fdeg; ec_ftrace;
    ec_trace]);;

(* ------------------------------------------------------------------------- *)
(* In an abelian group, (x^a y^b)^m x^n = x^(a m + n) y^(b m).               *)
(* ------------------------------------------------------------------------- *)

let ABELIAN_GROUP_ZPOW2_SUBST = prove
 (`!G (x:A) y a b m n.
        abelian_group G /\ x IN group_carrier G /\ y IN group_carrier G
        ==> group_mul G
              (group_zpow G (group_mul G (group_zpow G x a) (group_zpow G y b))
                          m)
              (group_zpow G x n) =
            group_mul G (group_zpow G x (a * m + n)) (group_zpow G y (b * m))`,
  ASM_SMT_TAC[ABELIAN_GROUP_MUL_ZPOW; GROUP_ZPOW; GROUP_ZPOW_MUL;
    GROUP_ZPOW_ADD; GROUP_MUL_ASSOC; abelian_group]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecfrob_iface;;
type_invention_error := ellport_ecfrob_tie;;
