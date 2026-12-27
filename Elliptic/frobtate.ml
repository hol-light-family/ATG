(* ========================================================================= *)
(* Base change of the function field of an elliptic curve, the q-power       *)
(* Frobenius over the algebraic closure of a finite field, and the           *)
(* specialization of the multiples of a point.                               *)
(*                                                                           *)
(* - Base change of the function field of E along a monomorphism h: f -> k   *)
(*   of fields is a monomorphism that takes constants to constants and the   *)
(*   coordinates X and Y to X and Y (FRA_FBASE_BASICS).                      *)
(* - If E has Delta <> 0 over the finite field f with q elements and k is    *)
(*   algebraically closed, then the curve E^h over k has Delta <> 0, q is a  *)
(*   power of the characteristic, the q-th power fixes the coefficients of   *)
(*   E^h, and the q-power Frobenius ec_qfrob k q is an automorphism of the   *)
(*   group E^h(k) (EC_QFROB_FINITE).                                         *)
(* - Over any field, the integer multiples of a point r of E over the        *)
(*   function field specialize to the multiples of the specialization of r   *)
(*   at all but finitely many affine points (FRB_FSPEC_POW, FRB_FSPEC_ZPOW). *)
(* ========================================================================= *)
(* Pruned for this repository: 6 of the 56 theorems of this file are kept.   *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/supersing.ml";;
needs "Elliptic/tatemod.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_frobtate_iface = !the_interface;;
let ellport_frobtate_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Type abbreviation for elements of the function field, removed at the      *)
(* end of the file.                                                          *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("ecL",
  `:((((1->num)->A)#((1->num)->A))#(((1->num)->A)#((1->num)->A))->bool)`);;

(* ------------------------------------------------------------------------- *)
(* Base change B = ec_fbase h E k on constants, X and Y.                     *)
(* ------------------------------------------------------------------------- *)

let FRA_FBASE_BASICS = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        field f /\ field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ring_monomorphism(ec_ffield(f,a1,a2,a3,a4,a6),
                              ec_ffield(k,h a1,h a2,h a3,h a4,h a6))
                             (ec_fbase h (f,a1,a2,a3,a4,a6) k) /\
            (!c. c IN ring_carrier f
                 ==> ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c) IN
                     ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
                     ec_fbase h (f,a1,a2,a3,a4,a6) k
                       (ec_fpoly(f,a1,a2,a3,a4,a6) (poly_const f c)) =
                     ec_fpoly(k,h a1,h a2,h a3,h a4,h a6)
                       (poly_const k (h c))) /\
            ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f) IN
            ring_carrier(ec_ffield(f,a1,a2,a3,a4,a6)) /\
            ec_fbase h (f,a1,a2,a3,a4,a6) k
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_X f)) =
            ec_fembed(k,h a1,h a2,h a3,h a4,h a6) (ec_X k) /\
            ec_fbase h (f,a1,a2,a3,a4,a6) k
              (ec_fembed(f,a1,a2,a3,a4,a6) (ec_Y f)) =
            ec_fembed(k,h a1,h a2,h a3,h a4,h a6) (ec_Y k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL EC_FBASE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC_ALL EC_FFIELD_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_GENERIC_POINT) THEN
  ASM_REWRITE_TAC[ec_curve] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `c:A` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[POLY_CONST] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER;
                    RING_MONOMORPHISM_IMP_HOMOMORPHISM; POLY_CONST];
      ASM_SIMP_TAC[POLY_COMPOSE_HOMOMORPHISM_CONST]];
    ASM_SMT_TAC[ec_generic; ec_map]]);;

(* ------------------------------------------------------------------------- *)
(* Frobenius over the algebraic closure of a finite field.                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Bookkeeping: the base-changed curve over k and the q-power Frobenius.     *)
(* ------------------------------------------------------------------------- *)

let EC_QFROB_FINITE = prove
 (`!f k (h:A->B) a1 a2 a3 a4 a6.
        field f /\ FINITE(ring_carrier f) /\
        algebraically_closed_field k /\ ring_monomorphism(f,k) h /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f)
        ==> h a1 IN ring_carrier k /\ h a2 IN ring_carrier k /\
            h a3 IN ring_carrier k /\ h a4 IN ring_carrier k /\
            h a6 IN ring_carrier k /\
            ~(ec_disc(k,h a1,h a2,h a3,h a4,h a6) = ring_0 k) /\
            ring_char k = ring_char f /\ prime(ring_char k) /\
            (?r. 1 <= r /\ CARD(ring_carrier f) = ring_char k EXP r) /\
            ring_pow k (h a1) (CARD(ring_carrier f)) = h a1 /\
            ring_pow k (h a2) (CARD(ring_carrier f)) = h a2 /\
            ring_pow k (h a3) (CARD(ring_carrier f)) = h a3 /\
            ring_pow k (h a4) (CARD(ring_carrier f)) = h a4 /\
            ring_pow k (h a6) (CARD(ring_carrier f)) = h a6 /\
            group_automorphism (ec_group(k,h a1,h a2,h a3,h a4,h a6))
                               (ec_qfrob k (CARD(ring_carrier f)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP RING_MONOMORPHISM_IMP_HOMOMORPHISM) THEN
  SUBGOAL_THEN `~(ec_disc(k,(h:A->B) a1,h a2,h a3,h a4,h a6) = ring_0 k)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[EC_DISC_MONOMORPHISM];
    ALL_TAC] THEN
  ASM_SMT_TAC[RING_CHAR_MONOMORPHIC_IMAGE; RING_HOMOMORPHISM_IN_CARRIER;
    FINITE_FIELD_CARD_CHAR_POW; RING_HOMOMORPHISM_POW; FINITE_FIELD_POW_CARD;
    EC_QFROB_HOM]);;

(* ------------------------------------------------------------------------- *)
(* Specialization of integer multiples of an arbitrary point of E(F(E)).     *)
(* ------------------------------------------------------------------------- *)

let FRB_FINITE_PAIR_MONO3 = prove
 (`!P Q R S U:A->B->bool.
        (!x y. P x y /\ Q x y /\ R x y /\ S x y ==> U x y)
        ==> FINITE {(x,y) | P x y /\ ~Q x y}
            ==> FINITE {(x,y) | P x y /\ ~R x y}
            ==> FINITE {(x,y) | P x y /\ ~S x y}
            ==> FINITE {(x,y) | P x y /\ ~U x y}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{(x,y) | (P:A->B->bool) x y /\ ~Q x y} UNION
              {(x,y) | P x y /\ ~R x y} UNION {(x,y) | P x y /\ ~S x y}` THEN
  ASM_SMT_TAC[FINITE_UNION]);;

let FRB_FSPEC_POW = prove
 (`!f a1 a2 a3 a4 a6:A r n.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) r
        ==> FINITE
             {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                      ~(ec_fdef(f,a1,a2,a3,a4,a6) (x,y) r /\
                        ec_fdef(f,a1,a2,a3,a4,a6) (x,y)
                         (group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                    r n) /\
                        ec_fspec(f,a1,a2,a3,a4,a6) (x,y)
                         (group_pow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                    r n) =
                        group_pow (ec_group(f,a1,a2,a3,a4,a6))
                          (ec_fspec(f,a1,a2,a3,a4,a6) (x,y) r) n)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL EC_FCURVE_GROUP) THEN
  MP_TAC(SPEC_ALL VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[group_pow] THENL
   [ASM_SIMP_TAC[ec_fdef; ec_fspec; EC_FDEF_COFINITE];
    ALL_TAC] THEN
  POP_ASSUM MP_TAC THEN
  MP_TAC(ISPECL
   [`f:A ring`; `a1:A`; `a2:A`; `a3:A`; `a4:A`; `a6:A`; `r:(ecL#ecL)option`;
    `group_pow (ec_group(ec_fcurve(f:A ring,a1,a2,a3,a4,a6))) r n`]
   EC_FSPEC_ADD) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[GROUP_POW; IN];
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_PAIR_MONO2 THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let FRB_FSPEC_ZPOW = prove
 (`!f a1 a2 a3 a4 a6:A r m.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        ~(ec_disc(f,a1,a2,a3,a4,a6) = ring_0 f) /\
        ec_curve(ec_fcurve(f,a1,a2,a3,a4,a6)) r
        ==> FINITE
             {(x,y) | ec_curve(f,a1,a2,a3,a4,a6) (SOME(x,y)) /\
                      ~(ec_fdef(f,a1,a2,a3,a4,a6) (x,y) r /\
                        ec_fdef(f,a1,a2,a3,a4,a6) (x,y)
                         (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                     r m) /\
                        ec_fspec(f,a1,a2,a3,a4,a6) (x,y)
                         (group_zpow (ec_group(ec_fcurve(f,a1,a2,a3,a4,a6)))
                                     r m) =
                        group_zpow (ec_group(f,a1,a2,a3,a4,a6))
                          (ec_fspec(f,a1,a2,a3,a4,a6) (x,y) r) m)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_THEN (X_CHOOSE_THEN `n:num` SUBST1_TAC)
    (SPEC `m:int` INT_IMAGE) THEN
  REWRITE_TAC[GROUP_ZPOW_POW] THENL
   [MATCH_MP_TAC FRB_FSPEC_POW THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL EC_FCURVE_GROUP) THEN
  MP_TAC(SPEC_ALL VME_EC_GROUP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC_ALL FRB_FSPEC_POW) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ_ALT] FINITE_PAIR_MONO) THEN
  ASM_SMT_TAC[EC_FSPEC_NEG]);;

(* ------------------------------------------------------------------------- *)
(* A set of points is finite if its affine points lie in a finite set of     *)
(* pairs.                                                                    *)
(* ------------------------------------------------------------------------- *)

let FRB_FINITE_OPTION = prove
 (`!(s:(A#B)option->bool) P.
        (!x y. SOME(x,y) IN s ==> P x y)
        ==> FINITE {(x,y) | P x y} ==> FINITE s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `NONE INSERT IMAGE SOME {(x:A,y:B) | P x y}` THEN
  ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; SUBSET; FORALL_OPTION_THM;
    FORALL_PAIR_THM; IN_INSERT; IN_IMAGE; option_INJ;
    UNWIND_THM1; IN_ELIM_PAIR_THM]);;

remove_type_abbrev "ecL";;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_frobtate_iface;;
type_invention_error := ellport_frobtate_tie;;
