(* ========================================================================= *)
(* Automorphisms of Weierstrass curves.                                      *)
(*                                                                           *)
(* The admissible changes of variables (u,r,s,t), u nonzero, over a field f  *)
(* form the set ec_covs f, and the automorphisms ec_aut E are the changes of *)
(* variables fixing E (IN_EC_COVS, IN_EC_AUT). They act on the points by     *)
(* group automorphisms (EC_AUT_POINTS). That (u,r,s,t) fixes E is five       *)
(* polynomial equations in u, r, s, t and the coefficients of E              *)
(* (EC_AUT_EQNS).                                                            *)
(* ========================================================================= *)
(* Pruned for this repository: 7 of the 112 theorems of this file are kept.  *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/minimal.ml";;
needs "Elliptic/ectors.ml";;
needs "Elliptic/ecweil.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_ecjinv_iface = !the_interface;;
let ellport_ecjinv_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Changes of variables and automorphisms.                                   *)
(* ------------------------------------------------------------------------- *)

(* The admissible changes of variables over f: u a unit, r, s, t in f.       *)

let ec_covs = new_definition
 `ec_covs (f:A ring) =
        {(u,r,s,t) | u IN ring_carrier f /\ ~(u = ring_0 f) /\
                     r IN ring_carrier f /\ s IN ring_carrier f /\
                     t IN ring_carrier f}`;;

(* The automorphisms: changes of variables fixing the curve.                 *)

let ec_aut = define
 `ec_aut (f:A ring,a1:A,a2:A,a3:A,a4:A,a6:A) =
        {(u,r,s,t) | (u,r,s,t) IN ec_covs f /\
                     ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) =
                     (f,a1,a2,a3,a4,a6)}`;;

(* ------------------------------------------------------------------------- *)
(* Membership in ec_covs and ec_aut.                                         *)
(* ------------------------------------------------------------------------- *)

let IN_EC_COVS = prove
 (`!f u r s t:A.
        (u,r,s,t) IN ec_covs f <=>
        u IN ring_carrier f /\ ~(u = ring_0 f) /\
        r IN ring_carrier f /\ s IN ring_carrier f /\ t IN ring_carrier f`,
  REWRITE_TAC[ec_covs; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[]);;

let IN_EC_AUT = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        (u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) <=>
        (u,r,s,t) IN ec_covs f /\
        ec_cov(f,a1,a2,a3,a4,a6) (u,r,s,t) = (f,a1,a2,a3,a4,a6)`,
  REWRITE_TAC[ec_aut; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The action on points.                                                     *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_POINTS = prove
 (`!f a1 a2 a3 a4 a6:A g.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f /\
        g IN ec_aut(f,a1,a2,a3,a4,a6)
        ==> group_automorphism (ec_group(f,a1,a2,a3,a4,a6))
                               (ec_cov_point f g)`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_EC_AUT; IN_EC_COVS] THEN
  ASM_SMT_TAC[group_automorphism; EC_COV_GROUP_ISOMORPHISM]);;

let EC_AUT_EQNS_LEMMA_1 = prove
 (`!f x y z:A.
        field f /\ x IN ring_carrier f /\ y IN ring_carrier f /\
        z IN ring_carrier f /\ ~(y = ring_0 f)
        ==> (ring_div f x y = z <=> x = ring_mul f y z)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RING_PULL_DIV] THEN
  ASM_MESON_TAC[RING_MUL_SYM]);;

let EC_AUT_EQNS_NUMERATORS_TAC =
  W(fun (asl,w) ->
    let divs = find_terms
     (fun t -> match t with
        Comb(Comb(Comb(Const("ring_div",_),_),_),_) -> true
      | _ -> false) w in
    MAP_EVERY (fun t ->
      let f = rand(rator(rator t)) and x = rand(rator t) in
      SUBGOAL_THEN
       (list_mk_icomb "IN" [x; list_mk_icomb "ring_carrier" [f]])
      ASSUME_TAC THENL [RING_CARRIER_TAC; ALL_TAC]) divs);;

(* ------------------------------------------------------------------------- *)
(* The equation ec_cov E (u,r,s,t) = E as five polynomial equations.         *)
(* ------------------------------------------------------------------------- *)

let EC_AUT_EQNS = prove
 (`!f a1 a2 a3 a4 a6 u r s t:A.
        field f /\
        a1 IN ring_carrier f /\ a2 IN ring_carrier f /\ a3 IN ring_carrier f /\
        a4 IN ring_carrier f /\ a6 IN ring_carrier f
        ==> ((u,r,s,t) IN ec_aut(f,a1,a2,a3,a4,a6) <=>
             u IN ring_carrier f /\ ~(u = ring_0 f) /\
             r IN ring_carrier f /\ s IN ring_carrier f /\
             t IN ring_carrier f /\
             ring_add f a1 (ring_mul f (ring_of_num f 2) s) =
             ring_mul f u a1 /\
             ring_sub f
              (ring_add f (ring_sub f a2 (ring_mul f s a1))
                          (ring_mul f (ring_of_num f 3) r))
              (ring_pow f s 2) =
             ring_mul f (ring_pow f u 2) a2 /\
             ring_add f (ring_add f a3 (ring_mul f r a1))
                        (ring_mul f (ring_of_num f 2) t) =
             ring_mul f (ring_pow f u 3) a3 /\
             ring_sub f
              (ring_add f
                (ring_sub f
                  (ring_add f (ring_sub f a4 (ring_mul f s a3))
                              (ring_mul f (ring_of_num f 2)
                                          (ring_mul f r a2)))
                  (ring_mul f (ring_add f t (ring_mul f r s)) a1))
                (ring_mul f (ring_of_num f 3) (ring_pow f r 2)))
              (ring_mul f (ring_of_num f 2) (ring_mul f s t)) =
             ring_mul f (ring_pow f u 4) a4 /\
             ring_sub f
              (ring_sub f
                (ring_sub f
                  (ring_add f
                    (ring_add f (ring_add f a6 (ring_mul f r a4))
                                (ring_mul f (ring_pow f r 2) a2))
                    (ring_pow f r 3))
                  (ring_mul f t a3))
                (ring_pow f t 2))
              (ring_mul f r (ring_mul f t a1)) =
             ring_mul f (ring_pow f u 6) a6)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_EC_AUT; IN_EC_COVS; ec_cov; PAIR_EQ; GSYM CONJ_ASSOC] THEN
  REPEAT(MATCH_MP_TAC(TAUT `(p ==> (q <=> q')) ==> (p /\ q <=> p /\ q')`) THEN
         DISCH_TAC) THEN
  EC_AUT_EQNS_NUMERATORS_TAC THEN
  ASM_SIMP_TAC[EC_AUT_EQNS_LEMMA_1; RING_POW; FIELD_POW_EQ_0]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_ecjinv_iface;;
type_invention_error := ellport_ecjinv_tie;;
