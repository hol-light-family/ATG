(* ========================================================================= *)
(* The filtration of an elliptic curve at a prime of a number field, and the *)
(* valuation of the parameter t = x/y on the multiples of a point.           *)
(*                                                                           *)
(* For y^2 = x^3 + a x^2 + b x + c with a, b, c P-integral at a prime P of a *)
(* number field k, with points in the filtration E_mu (nf_ec_filt, and       *)
(* nf_ec_tcoord for t, of nfreduce.ml) and v the valuation at P:             *)
(* - a point of E_1 other than O has t <> 0, and it lies in E_mu with        *)
(*   v(t) = mu for some mu >= 1 (SVT_TCOORD_NZ, SVI_EXACT_LEVEL);            *)
(* - for Q in E_nu, n Q is in E_nu and t(n Q) == n t(Q) mod P^(3 nu)         *)
(*   (SVI_FILT_ZPOW);                                                        *)
(* - v(t(s Q)) = v(s) + v(t(Q)) for Q in E_1 other than O and v(s) <= 1,     *)
(*   and v(t(p^j Q)) = j + v(t(Q)) at unramified P when Delta <> 0, with p   *)
(*   the residue characteristic (SVI_TCOORD_MUL_STEP, SVI_TCOORD_PPOW);      *)
(* - the reduced group is finite, and at good reduction the multiples of     *)
(*   its order send every point of E(k) into E_1 (SVT_RESIDUE_GROUP,         *)
(*   SVT_FILT_MULTIPLE).                                                     *)
(* ========================================================================= *)
(* Pruned for this repository: 11 of the 195 theorems of this file are kept. *)

(* The common needs lines of the files on elliptic curves, and the priority  *)
(* wrapper below; see Elliptic/elliptic_base.ml.                             *)
needs "Elliptic/elliptic_base.ml";;

needs "Elliptic/nfreduce.ml";;

(* This file's body runs under prioritize_real() and type_invention_error := *)
(* true, with the caller's interface and flag saved here and restored at the *)
(* end of the file. prioritize_num() comes first, so that num has priority   *)
(* under real: a symbol without a real instance (divides, coprime, gcd)      *)
(* takes num whatever the caller's priority.                                 *)
let ellport_formalgroup_iface = !the_interface;;
let ellport_formalgroup_tie = !type_invention_error;;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* E_mu is contained in E_1 for mu >= 1.                                     *)
(* ------------------------------------------------------------------------- *)

let SVB_CH_FILT_1 = prove
 (`!(k:A ring) P mu Q.
        1 <= mu /\ nf_ec_filt k P mu Q ==> nf_ec_filt k P 1 Q`,
  REPEAT GEN_TAC THEN SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; nf_ec_filt] THEN
  ASM_SMT_TAC[NF_PMULT_MONO]);;

(* ------------------------------------------------------------------------- *)
(* Valuations of the parameter t on the multiples of a point.                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Valuations: approximations, exact levels, units.                          *)
(* ------------------------------------------------------------------------- *)

let SVI_VAL_APPROX = prove
 (`!k:A ring P N x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        x IN ring_carrier k /\ y IN ring_carrier k /\ ~(y = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P y < &N /\
        nf_pmult k P N (ring_sub k x y)
        ==> ~(x = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P x =
            dedekind_valuation (ring_of_integers k,k) I P y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(x:A = ring_0 k)` ASSUME_TAC THENL
   [ASM_SMT_TAC[nf_pmult; RING_SUB_LZERO; RING_NEG_EQ_0; NUMBER_FIELD_VALUATION_NEG];
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `ring_sub k x y = ring_0 (k:A ring)` THENL
   [ASM_MESON_TAC[RING_SUB_EQ_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `y:A`; `ring_sub k x y:A`]
    NUMBER_FIELD_VALUATION_ADD_STRICT) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[nf_pmult];
    ALL_TAC] THEN
  ASM_SIMP_TAC[RING_RULE
   `!r x y:A. x IN ring_carrier r /\ y IN ring_carrier r
              ==> ring_add r y (ring_sub r x y) = x`]);;

let SVI_EXACT_LEVEL = prove
 (`!k:A ring P a b c Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q /\
        ~(Q = NONE)
        ==> ?mu. 1 <= mu /\ nf_ec_filt k P mu Q /\
                 ~(nf_ec_tcoord k Q = ring_0 k) /\
                 dedekind_valuation (ring_of_integers k,k) I P
                   (nf_ec_tcoord k Q) = &mu`,
  REPEAT GEN_TAC THEN SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT] THEN
  ASM_SMT_TAC[NF_EC_FILT_MAXLEVEL; nf_ec_tcoord; nf_pmult; nf_ec_filt]);;

let SVI_RING_OF_INT_UNIT = prove
 (`!k:A ring P s.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ~(&(ring_char(nf_residue_field k P)) divides s)
        ==> nf_pint k P (ring_of_int k s) /\
            ~nf_pmult k P 1 (ring_of_int k s) /\
            ~(ring_of_int k s = ring_0 k) /\
            dedekind_valuation (ring_of_integers k,k) I P
              (ring_of_int k s) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nf_pint k P (ring_of_int k s:A) /\ ~nf_pmult k P 1 (ring_of_int k s)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[NF_PINT_INTEGER; RING_OF_INT_IN_RING_OF_INTEGERS];
      ALL_TAC] THEN
    UNDISCH_TAC
     `~(&(ring_char(nf_residue_field (k:A ring) P)) divides (s:int))` THEN
    SPEC_TAC(`s:int`,`s:int`) THEN
    REWRITE_TAC[FORALL_INT_CASES; RING_OF_INT_CASES; INT_DIVIDES_RNEG;
                GSYM num_divides] THEN
    ASM_SMT_TAC[NF_PMULT_NEG; RING_NEG_NEG; RING_OF_NUM; NF_RESIDUE_CHAR];
    ASM_SMT_TAC[NF_PINT_UNIT]]);;

(* ------------------------------------------------------------------------- *)
(* Integer multiples in E_nu, and the t-coordinate of multiples in E_1.      *)
(* ------------------------------------------------------------------------- *)

let SVI_FILT_ZPOW = prove
 (`!k:A ring P nu a b c Q n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        1 <= nu /\ nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P nu Q
        ==> ec_curve(k,ring_0 k,a,ring_0 k,b,c)
             (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n) /\
            nf_ec_filt k P nu
             (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n) /\
            nf_pmult k P (3 * nu)
             (ring_sub k
               (nf_ec_tcoord k
                 (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n))
               (ring_mul k (ring_of_int k n) (nf_ec_tcoord k Q)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
    check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
  MP_TAC(ISPECL [`k:A ring`; `ring_0 k:A`; `a:A`; `ring_0 k:A`; `b:A`;
                 `c:A`] EC_GROUP) THEN
  ASM_REWRITE_TAC[RING_0] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  SPEC_TAC(`n:int`,`n:int`) THEN
  ASM_REWRITE_TAC[FORALL_INT_CASES; GROUP_ZPOW_POW; RING_OF_INT_CASES] THEN CONJ_TAC THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `nu:num`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `m:num`] NFF_MUL) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c))
              (Q:(A#A)option) m`,`R:(A#A)option`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NF_EC_FILT_NEG] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC EC_CURVE_NEG THEN ASM_SIMP_TAC[RING_0]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NF_PMULT_NEG) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`k:A ring`; `a:A`; `b:A`; `c:A`; `R:(A#A)option`]
    NFF_TCOORD_CARRIER) THEN
  MP_TAC(SPEC_ALL NFF_TCOORD_CARRIER) THEN
  MP_TAC(ISPECL [`k:A ring`; `m:num`] RING_OF_NUM) THEN
  ASM_SIMP_TAC[] THEN
  SPEC_TAC(`nf_ec_tcoord k (R:(A#A)option)`,`t:A`) THEN
  SPEC_TAC(`nf_ec_tcoord k (Q:(A#A)option)`,`s:A`) THEN
  SPEC_TAC(`ring_of_num k m:A`,`u:A`) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT STRIP_TAC THEN RING_TAC);;

let SVI_TCOORD_MUL_STEP = prove
 (`!k:A ring P a b c Q s.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q /\
        ~(Q = NONE) /\ ~(s = 0) /\
        dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k s) <= &1
        ==> ec_curve(k,ring_0 k,a,ring_0 k,b,c)
             (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q s) /\
            nf_ec_filt k P 1
             (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q s) /\
            ~(group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q s = NONE) /\
            dedekind_valuation (ring_of_integers k,k) I P
             (nf_ec_tcoord k
               (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q s)) =
            dedekind_valuation (ring_of_integers k,k) I P (ring_of_num k s) +
            dedekind_valuation (ring_of_integers k,k) I P (nf_ec_tcoord k Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
  MP_TAC(SPEC_ALL SVI_EXACT_LEVEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `mu:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `1`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `s:num`] NFF_MUL) THEN
  MP_TAC(ISPECL [`k:A ring`; `P:A->bool`; `mu:num`; `a:A`; `b:A`; `c:A`;
                 `Q:(A#A)option`; `s:num`] NFF_MUL) THEN
  ASM_SMT_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0; number_field; DIVIDES_ZERO;
    NFF_TCOORD_CARRIER; SVI_VAL_APPROX; RING_MUL; INTEGRAL_DOMAIN_MUL_EQ_0;
    FIELD_IMP_INTEGRAL_DOMAIN; NUMBER_FIELD_VALUATION_MUL; nf_ec_tcoord]);;

let SVI_TCOORD_PPOW = prove
 (`!k:A ring P a b c j Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        ramification_index (integer_ring,ring_of_integers k)
          (ring_of_int k) P = 1 /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~(ec_disc(k,ring_0 k,a,ring_0 k,b,c) = ring_0 k) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q /\
        ~(Q = NONE)
        ==> ec_curve(k,ring_0 k,a,ring_0 k,b,c)
             (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q
                        (ring_char(nf_residue_field k P) EXP j)) /\
            nf_ec_filt k P 1
             (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q
                        (ring_char(nf_residue_field k P) EXP j)) /\
            ~(group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q
                        (ring_char(nf_residue_field k P) EXP j) = NONE) /\
            dedekind_valuation (ring_of_integers k,k) I P
             (nf_ec_tcoord k
               (group_pow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q
                          (ring_char(nf_residue_field k P) EXP j))) =
            &j + dedekind_valuation (ring_of_integers k,k) I P
              (nf_ec_tcoord k Q)`,
  let tac =
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP NUMBER_FIELD_IMP_FIELD) THEN
    MAP_EVERY (fun t -> FIRST_ASSUM(ASSUME_TAC o MATCH_MP NFF_PINT_CARRIER o
      check (fun th -> rand(concl th) = t))) [`a:A`; `b:A`; `c:A`] THEN
    SUBGOAL_THEN
     `(Q:(A#A)option) IN group_carrier(ec_group(k,ring_0 k,a,ring_0 k,b,c))`
    ASSUME_TAC THENL
     [ASM_SMT_TAC[EC_GROUP_NONSINGULAR; RING_0; ec_nonsingular; IN];
      ALL_TAC] in
  REPLICATE_TAC 5 GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN STRIP_TAC THENL
   [tac THEN ASM_SIMP_TAC[EXP; GROUP_POW_1; INT_ADD_LID]; ALL_TAC] THEN
  tac THEN ASM_SMT_TAC[EXP; GROUP_POW_MUL; NF_RESIDUE_CHAR;
    SVI_TCOORD_MUL_STEP; PRIME_IMP_NZ]);;

(* ------------------------------------------------------------------------- *)
(* Division: x in P^(m + n) and v(y) <= m give x / y in P^n.                 *)
(* ------------------------------------------------------------------------- *)

let SVI_PMULT_DIV = prove
 (`!k:A ring P m n x y.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pmult k P (m + n) x /\ y IN ring_carrier k /\ ~(y = ring_0 k) /\
        dedekind_valuation (ring_of_integers k,k) I P y <= &m
        ==> nf_pmult k P n (ring_div k x y)`,
  ASM_SMT_TAC[nf_pmult; ring_div; RING_MUL_LZERO; RING_INV;
    RING_DIV; NUMBER_FIELD_VALUATION_DIV]);;

(* ------------------------------------------------------------------------- *)
(* The reduced group is finite and nontrivial, and multiples of its order    *)
(* send any point of E(k) into E_1 (the kernel of reduction).                *)
(* ------------------------------------------------------------------------- *)

let SVT_RESIDUE_GROUP = prove
 (`!k:A ring P a b c.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c
        ==> FINITE(group_carrier
                    (ec_group(nf_residue_field k P,
                              ring_0(nf_residue_field k P),nf_residue k P a,
                              ring_0(nf_residue_field k P),nf_residue k P b,
                              nf_residue k P c))) /\
            ~(CARD(group_carrier
                    (ec_group(nf_residue_field k P,
                              ring_0(nf_residue_field k P),nf_residue k P a,
                              ring_0(nf_residue_field k P),nf_residue k P b,
                              nf_residue k P c))) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `FINITE(group_carrier
            (ec_group(nf_residue_field k P,
                      ring_0(nf_residue_field k P),nf_residue k P a,
                      ring_0(nf_residue_field k P),nf_residue k P b,
                      nf_residue k (P:A->bool) c)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `ec_curve(nf_residue_field k P,
                         ring_0(nf_residue_field k P),nf_residue k P a,
                         ring_0(nf_residue_field k P),nf_residue k P b,
                         nf_residue k (P:A->bool) c)` THEN
    ASM_SIMP_TAC[EC_CARD_FIBRES; EC_GROUP; RING_0; NF_RESIDUE; NF_RESIDUE_FIELD; SUBSET; IN;
      EC_POINTS_IMP_CURVE];
    ASM_SIMP_TAC[CARD_EQ_0; GSYM MEMBER_NOT_EMPTY] THEN
    MESON_TAC[GROUP_ID]]);;

let SVT_FILT_MULTIPLE = prove
 (`!k:A ring P a b c Q n.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ~nf_pmult k P 1 (ec_disc(k,ring_0 k,a,ring_0 k,b,c)) /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\
        &(CARD(group_carrier
                (ec_group(nf_residue_field k P,
                          ring_0(nf_residue_field k P),nf_residue k P a,
                          ring_0(nf_residue_field k P),nf_residue k P b,
                          nf_residue k P c)))) divides n
        ==> nf_ec_filt k P 1
             (group_zpow (ec_group(k,ring_0 k,a,ring_0 k,b,c)) Q n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL SVT_RESIDUE_GROUP) THEN
  MP_TAC(SPEC_ALL NF_EC_REDUCE_GROUP_HOMOMORPHISM) THEN
  MP_TAC(SPEC_ALL NF_EC_REDUCE_KERNEL) THEN
  MP_TAC(SPEC_ALL NFR_EC_REDUCE_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ABBREV_TAC `G = ec_group(k:A ring,ring_0 k,a,ring_0 k,b,c)` THEN
  ABBREV_TAC `H = ec_group(nf_residue_field (k:A ring) P,
                           ring_0(nf_residue_field k P),nf_residue k P a,
                           ring_0(nf_residue_field k P),nf_residue k P b,
                           nf_residue k P c)` THEN
  DISCH_TAC THEN DISCH_TAC THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nf_ec_reduce (k:A ring) P Q IN group_carrier H`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [group_homomorphism]) THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; IN];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_zpow G (Q:(A#A)option) n IN
    group_kernel (G,H) (nf_ec_reduce (k:A ring) P)`
  MP_TAC THENL
   [REWRITE_TAC[group_kernel; IN_ELIM_THM] THEN
    ASM_SMT_TAC[GROUP_ZPOW; GROUP_HOMOMORPHISM_ZPOW; GROUP_ZPOW_EQ_ID; INT_DIVIDES_TRANS;
      num_divides; GROUP_ELEMENT_ORDER_DIVIDES_GROUP_ORDER; IN];
    ASM_SIMP_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Points of E_1 other than O have nonzero t-coordinate.                     *)
(* ------------------------------------------------------------------------- *)

let SVT_TCOORD_NZ = prove
 (`!k:A ring P a b c Q.
        number_field k /\ prime_ideal (ring_of_integers k) P /\
        ~(P = {ring_0 k}) /\
        nf_pint k P a /\ nf_pint k P b /\ nf_pint k P c /\
        ec_curve(k,ring_0 k,a,ring_0 k,b,c) Q /\ nf_ec_filt k P 1 Q /\
        ~(Q = NONE)
        ==> nf_ec_tcoord k Q IN ring_carrier k /\
            ~(nf_ec_tcoord k Q = ring_0 k)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`Q:(A#A)option`,`Q:(A#A)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; option_DISTINCT;
              nf_ec_tcoord] THEN
  ASM_SMT_TAC[NF_EC_FILT_MAXLEVEL; nf_ec_filt; nf_pmult]);;

(* The caller's interface and type_invention_error again.                    *)
the_interface := ellport_formalgroup_iface;;
type_invention_error := ellport_formalgroup_tie;;
