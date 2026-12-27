(* ========================================================================= *)
(* Changes of variables and points of a Weierstrass curve under a            *)
(* monomorphism h of fields: the image of a change of variables is a change  *)
(* of variables, takes the image curve to the image of the changed curve,    *)
(* and its map on points commutes with ec_map h (EC_COV_MONOMORPHIC_IMAGE);  *)
(* ec_map h is one to one on the points of a curve                           *)
(* (EC_MAP_INJECTIVE_ON_CURVE).                                              *)
(* ========================================================================= *)
(* Pruned for this repository: 2 of the 48 theorems of this file are kept.   *)

needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/isogkernel.ml";;

let veluquot_saved_interface = !the_interface;;
let veluquot_saved_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A change of variables under a monomorphism h of fields: the image is a    *)
(* change of variables, takes the image curve to the image of the changed    *)
(* curve, and its map on points commutes with ec_map h.                      *)
(* ------------------------------------------------------------------------- *)

let EC_COV_MONOMORPHIC_IMAGE = prove
 (`!k l (h:A->B) a1 a2 a3 a4 a6 u r s t b1 b2 b3 b4 b6.
        field k /\ ring_monomorphism(k,l) h /\
        a1 IN ring_carrier k /\ a2 IN ring_carrier k /\ a3 IN ring_carrier k /\
        a4 IN ring_carrier k /\ a6 IN ring_carrier k /\
        (u,r,s,t) IN ec_covs k /\
        ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) = (k,b1,b2,b3,b4,b6)
        ==> h u IN ring_carrier l /\ ~(h u = ring_0 l) /\
            h r IN ring_carrier l /\ h s IN ring_carrier l /\
            h t IN ring_carrier l /\
            ec_cov(l,h a1,h a2,h a3,h a4,h a6) (h u,h r,h s,h t) =
            (l,h b1,h b2,h b3,h b4,h b6) /\
            (!x y. x IN ring_carrier k /\ y IN ring_carrier k
                   ==> ec_cov_point l (h u,h r,h s,h t) (SOME(h x,h y)) =
                       ec_map h (ec_cov_point k (u,r,s,t) (SOME(x,y))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_EC_COVS] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [ring_monomorphism]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_MESON_TAC[RING_MONOMORPHISM_EQ_0];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    ASM_SMT_TAC[RING_HOMOMORPHISM_IN_CARRIER];
    UNDISCH_TAC
     `ec_cov(k,a1,a2,a3,a4,a6) (u,r,s,t) =
      (k:A ring,b1:A,b2:A,b3:A,b4:A,b6:A)` THEN
    REWRITE_TAC[ec_cov; PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
      (ASSUME `field(k:A ring)`)
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
    REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[ec_cov_point; ec_map; option_INJ; PAIR_EQ] THEN
    CONV_TAC(ONCE_DEPTH_CONV(FIELD_HOMOMORPHISM_IMAGE_CONV
      (ASSUME `field(k:A ring)`)
      (ASSUME `ring_homomorphism(k,l) (h:A->B)`))) THEN
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* More on ec_map: a monomorphism is one to one on the points of a curve.    *)
(* ------------------------------------------------------------------------- *)

let EC_MAP_INJECTIVE_ON_CURVE = prove
 (`!k k' (h:A->B) a1 a2 a3 a4 a6 p q.
        ring_monomorphism(k,k') h /\
        ec_curve(k,a1,a2,a3,a4,a6) p /\ ec_curve(k,a1,a2,a3,a4,a6) q /\
        ec_map h p = ec_map h q
        ==> p = q`,
  MATCH_ACCEPT_TAC SSA_EC_MAP_INJ);;

the_interface := veluquot_saved_interface;;
type_invention_error := veluquot_saved_tie;;
