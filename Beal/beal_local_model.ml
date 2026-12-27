(* ========================================================================= *)
(* Local models: the index type of the inner stages with its exhaustion      *)
(* ultrafilter, the local model (an inner laboratory: a price on a field B   *)
(* of characteristic 0 in which the prime p is small, a subring O of lab     *)
(* scalars, stage subrings S i with finite quotient rings R i), the          *)
(* threshold, the reduction red and the chosen lift.                         *)
(*                                                                           *)
(*   :(B)beal_lm_iota              the index type (a new type, with its      *)
(*                                 bijections beal_lm_iota_mk, _dest)        *)
(*   beal_lm_prec i, beal_lm_seqs i  the two components of the index i       *)
(*   beal_lm_u                     the exhaustion ultrafilter                *)
(*   Lm:beal_lm with beal_lm_local_model p Lm    a local model               *)
(*   beal_lm_pm Lm                 its price model                           *)
(*   beal_lm_o Lm, beal_lm_s Lm i  the subring O, the stage subring S i      *)
(*   beal_lm_r Lm i, beal_lm_pi Lm i  the ring R i, the map pi i onto it     *)
(*   beal_lm_threshold p Lm i      the threshold                             *)
(*   beal_lm_red Lm i x            the reduction of x                        *)
(*   beal_lm_lift Lm i x           the chosen lift of x                      *)
(*                                                                           *)
(* Theorems.                                                                 *)
(* - The index type and the ultrafilter: BEAL_LM_IOTA_EXISTS, _SEQS_FINITE,  *)
(*   _IOTA_MK (the new type and its constructor), BEAL_LM_PREC_POS,          *)
(*   BEAL_LM_U_EXISTS and BEAL_LM_U (the @, and that beal_lm_u is an         *)
(*   ultrafilter), BEAL_LM_EVENTUALLY_GE_MEM.                                *)
(* - The conditions and the typing facts of a local model, one theorem       *)
(*   each: BEAL_LM_PRIME, _PM, _CHAR_ZERO, _AV_P_LT, _HAS_QBAR, _O_SUBRING,  *)
(*   _O_LE_INT, _MEM_O_OF_LT, _MEM_O_OF_ALG, _S_SUBRING, _S_LE_O,            *)
(*   _EVENTUALLY_MEM_S_SEQ, _FINITE, _PI, _PI_SURJ, _PI_EQ_ZERO; the         *)
(*   derived typing facts BEAL_LM_FIELD, _S_CARRIER.                         *)
(* - Consequences: BEAL_LM_MEM_O_OF_IS_INTEGRAL, _AV_LE_ONE,                 *)
(*   _AV_LE_ONE_OF_MEM, _EVENTUALLY_MEM_S, _AV_P_POS; the threshold:         *)
(*   BEAL_LM_THRESHOLD_POS, _THRESHOLD_LT, _TENDSTO_THRESHOLD, _PI_EQ_IFF;   *)
(*   the reduction: BEAL_LM_RED (its value is in R i for every x),           *)
(*   _RED_OF_MEM, _RED_EQ_IFF, _RED_ZERO, _RED_ONE, _RED_ADD, _RED_MUL,      *)
(*   _RED_SUB, _RED_POW, _RED_NAT_CAST; the lift: BEAL_LM_LIFT_AUX,          *)
(*   _LIFT_MEM, _LIFT_AV, _RED_LIFT, _LIFT_RED_SUB.                          *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The index type (B)beal_lm_iota is a new type: the pairs (n,s) of a      *)
(*   number n and a finite set s of sequences num->B, so that no statement   *)
(*   about a local model has a condition on the index. beal_lm_prec i is     *)
(*   n + 1 and beal_lm_seqs i is s (BEAL_LM_IOTA_MK).                        *)
(* - beal_lm_u is an ultrafilter (a net with lib_ultrafilter,                *)
(*   Tensor/lib_nets.ml) along which k <= beal_lm_prec i and                 *)
(*   s SUBSET beal_lm_seqs i hold eventually, for every k and every finite   *)
(*   s; it is chosen by @, and the existence theorem BEAL_LM_U_EXISTS is     *)
(*   proved. A limit along it is written with --->                           *)
(*   (BEAL_LM_TENDSTO_THRESHOLD).                                            *)
(* - A local model is the tuple Lm = (Lp,O,S,R,pi):beal_lm: Lp:beal_pmb the  *)
(*   price model on B (beal_lm_pm Lm), O:B->bool,                            *)
(*   S:(B)beal_lm_iota->B->bool, R i an (idx)ring (a finite ring that        *)
(*   enters as data is carried by idx), pi i:B->idx (only its values on S i  *)
(*   matter; it is not normalized). The validity predicate                   *)
(*   beal_lm_local_model p Lm has one conjunct for each condition and for    *)
(*   each typing fact: prime p, the price model, characteristic 0 (that      *)
(*   the ring k of the price model is a field follows from the price         *)
(*   model: BEAL_LM_FIELD), O and S i subrings (subring_of), R i finite,     *)
(*   pi i a ring homomorphism on the ring subring_generated k (S i), whose   *)
(*   carrier is S i (BEAL_LM_S_CARRIER). p is an argument of the predicate   *)
(*   and of beal_lm_threshold.                                               *)
(* - The condition BEAL_LM_HAS_QBAR, a ring homomorphism from the algebraic  *)
(*   closure of Q into k, is ?h. ring_homomorphism (algebraic_numbers,k) h   *)
(*   (algebraic_numbers of ANT/algebraic_numbers.ml, the algebraic closure   *)
(*   of Q inside the complex numbers, as in Tensor/tr_basic.ml).             *)
(* - Algebraic over Q, for x in the field k of characteristic 0, is          *)
(*   algebraic_over (subfield_generated k {},k) I x (algebraic over the      *)
(*   prime field; the form of ANT/numfield.ml and of                         *)
(*   ALGEBRAIC_OVER_PRIME_SUBFIELD_NUM_INTEGRAL_MULTIPLE); integral over Z   *)
(*   is integral_element (integer_ring,k) (ring_of_int k) x (the form of     *)
(*   ring_of_integers). Both include x IN ring_carrier k.                    *)
(* - beal_lm_lift is the @ of the property of BEAL_LM_LIFT_AUX.              *)
(* - Typing is explicit: x IN ring_carrier (beal_lm_r Lm i) in the           *)
(*   statements on the lift.                                                 *)
(* - BEAL_LM_RED_OF_MEM and BEAL_LM_PREC_POS hold without the hypothesis     *)
(*   beal_lm_local_model.                                                    *)
(*                                                                           *)
(* Inputs: Beal/beal_cone_price_model.ml (beal_pmb, beal_cone_price_model,   *)
(* beal_cone_pm_ring, _av, _int); through the prelude Tensor/lib_nets.ml,    *)
(* ANT/algebraic_numbers.ml, ANT/integral.ml, Library/fieldtheory.ml.        *)
(* The tactic BEAL_LM_STAGE_TAC adds the facts of the stage i.               *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)
(* Pruned for this repository: 62 of the 70 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_cone_price_model.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The index type of the inner stages.                                       *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_IOTA_EXISTS = prove
 (`?i:num#((num->B)->bool). FINITE(SND i)`,
  EXISTS_TAC `0,({}:(num->B)->bool)` THEN REWRITE_TAC[FINITE_EMPTY]);;

let BEAL_LM_IOTA_TYBIJ = new_type_definition "beal_lm_iota"
  ("beal_lm_iota_mk","beal_lm_iota_dest") BEAL_LM_IOTA_EXISTS;;

let beal_lm_prec = new_definition
 `beal_lm_prec (i:(B)beal_lm_iota) = FST(beal_lm_iota_dest i) + 1`;;

(* The second component of the index: a finite set of sequences *)
let beal_lm_seqs = new_definition
 `beal_lm_seqs (i:(B)beal_lm_iota) = SND(beal_lm_iota_dest i)`;;

let BEAL_LM_SEQS_FINITE = prove
 (`!i:(B)beal_lm_iota. FINITE(beal_lm_seqs i)`,
  GEN_TAC THEN REWRITE_TAC[beal_lm_seqs] THEN
  MP_TAC(ISPEC `beal_lm_iota_dest (i:(B)beal_lm_iota)`
    (CONJUNCT2 BEAL_LM_IOTA_TYBIJ)) THEN
  REWRITE_TAC[CONJUNCT1 BEAL_LM_IOTA_TYBIJ]);;

(* The pair (n,s) as an index *)
let BEAL_LM_IOTA_MK = prove
 (`!n (s:(num->B)->bool).
        FINITE s
        ==> beal_lm_prec (beal_lm_iota_mk (n,s)) = n + 1 /\
            beal_lm_seqs (beal_lm_iota_mk (n,s)) = s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[beal_lm_prec; beal_lm_seqs] THEN
  SUBGOAL_THEN
   `beal_lm_iota_dest (beal_lm_iota_mk (n,(s:(num->B)->bool))) = (n,s)`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM(CONJUNCT2 BEAL_LM_IOTA_TYBIJ)] THEN ASM_REWRITE_TAC[]);;

let BEAL_LM_PREC_POS = prove
 (`!i:(B)beal_lm_iota. 0 < beal_lm_prec i`,
  REWRITE_TAC[beal_lm_prec] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The exhaustion ultrafilter.                                               *)
(* ------------------------------------------------------------------------- *)

(* The existence theorem of the choice: an ultrafilter along which           *)
(* k <= beal_lm_prec i and s SUBSET beal_lm_seqs i hold eventually           *)
let BEAL_LM_U_EXISTS = prove
 (`?u:((B)beal_lm_iota)net.
        lib_ultrafilter u /\
        !k s. FINITE s
              ==> eventually
                    (\i. k <= beal_lm_prec i /\ s SUBSET beal_lm_seqs i) u`,
  ABBREV_TAC
   `fb = {{i:(B)beal_lm_iota | k <= beal_lm_prec i /\
                               s SUBSET beal_lm_seqs i} |
          k,s | FINITE s}` THEN
  SUBGOAL_THEN
   `!a b:(B)beal_lm_iota->bool. a IN fb /\ b IN fb ==> a INTER b IN fb`
  ASSUME_TAC THENL
   [EXPAND_TAC "fb" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
     (X_CHOOSE_THEN `k1:num` (X_CHOOSE_THEN `s1:(num->B)->bool`
        STRIP_ASSUME_TAC))
     (X_CHOOSE_THEN `k2:num` (X_CHOOSE_THEN `s2:(num->B)->bool`
        STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`MAX k1 k2`; `(s1:(num->B)->bool) UNION s2`] THEN
    ASM_REWRITE_TAC[FINITE_UNION; EXTENSION; IN_INTER; IN_ELIM_THM;
                    UNION_SUBSET] THEN
    GEN_TAC THEN
    REWRITE_TAC[ARITH_RULE `MAX a b <= c <=> a <= c /\ b <= c`] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(ISPEC `lib_net_of (fb:((B)beal_lm_iota->bool)->bool)`
    LIB_ULTRAFILTER_EXISTS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[trivial_limit] THEN ASM_SIMP_TAC[LIB_EVENTUALLY_NET_OF] THEN
    REWRITE_TAC[DE_MORGAN_THM; NOT_EXISTS_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
      EXISTS_TAC `{i:(B)beal_lm_iota | 0 <= beal_lm_prec i /\
                                      {} SUBSET beal_lm_seqs i}` THEN
      EXPAND_TAC "fb" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      MAP_EVERY EXISTS_TAC [`0`; `{}:(num->B)->bool`] THEN
      REWRITE_TAC[FINITE_EMPTY];
      X_GEN_TAC `a:(B)beal_lm_iota->bool` THEN EXPAND_TAC "fb" THEN
      REWRITE_TAC[IN_ELIM_THM; TAUT `~(p /\ q) <=> p ==> ~q`] THEN
      REWRITE_TAC[TAUT `~p \/ q <=> p ==> q`] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `s:(num->B)->bool`
        STRIP_ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[NOT_FORALL_THM; IN_ELIM_THM] THEN
      EXISTS_TAC `beal_lm_iota_mk (k,(s:(num->B)->bool))` THEN
      ASM_SIMP_TAC[BEAL_LM_IOTA_MK; SUBSET_REFL] THEN ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `u:((B)beal_lm_iota)net` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `s:(num->B)->bool`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `\i:(B)beal_lm_iota. k <= beal_lm_prec i /\ s SUBSET beal_lm_seqs i` o
    GEN_REWRITE_RULE I [lib_tendsto]) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LIB_EVENTUALLY_NET_OF] THEN DISJ2_TAC THEN
  EXISTS_TAC `{i:(B)beal_lm_iota | k <= beal_lm_prec i /\
                                  s SUBSET beal_lm_seqs i}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN EXPAND_TAC "fb" THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `s:(num->B)->bool`] THEN ASM_REWRITE_TAC[]);;

let beal_lm_u = new_definition
 `beal_lm_u = @u:((B)beal_lm_iota)net.
     lib_ultrafilter u /\
     !k s. FINITE s
           ==> eventually
                 (\i. k <= beal_lm_prec i /\ s SUBSET beal_lm_seqs i) u`;;

(* beal_lm_u is an ultrafilter *)
let BEAL_LM_U = prove
 (`lib_ultrafilter (beal_lm_u:((B)beal_lm_iota)net)`,
  REWRITE_TAC[beal_lm_u] THEN
  MP_TAC(INST_TYPE [`:B`,`:B`] BEAL_LM_U_EXISTS) THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[]);;

let BEAL_LM_EVENTUALLY_GE_MEM = prove
 (`!k (s:(num->B)->bool).
        FINITE s
        ==> eventually (\i. k <= beal_lm_prec i /\ s SUBSET beal_lm_seqs i)
                       beal_lm_u`,
  REWRITE_TAC[beal_lm_u] THEN
  MP_TAC(INST_TYPE [`:B`,`:B`] BEAL_LM_U_EXISTS) THEN
  DISCH_THEN(MP_TAC o SELECT_RULE) THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Local models.                                                             *)
(* ------------------------------------------------------------------------- *)

(* The type of a local model: (Lp, O, S, R, pi) over the arena type B *)
new_type_abbrev("beal_lm",
 `:beal_pmb#(B->bool)#((B)beal_lm_iota->B->bool)#
   ((B)beal_lm_iota->(idx)ring)#((B)beal_lm_iota->B->idx)`);;

(* The type beal_sm of a scaled model over the complex numbers.              *)
new_type_abbrev("beal_sm_cx",
  `:(complex->B)#I net#(I->beal_lm)#(I->real)#(I->real)`);;

let beal_lm_pm = new_definition
 `beal_lm_pm (Lm:beal_lm) = FST Lm`;;

let beal_lm_o = new_definition
 `beal_lm_o (Lm:beal_lm) = FST(SND Lm)`;;

let beal_lm_s = new_definition
 `beal_lm_s (Lm:beal_lm) = FST(SND(SND Lm))`;;

let beal_lm_r = new_definition
 `beal_lm_r (Lm:beal_lm) = FST(SND(SND(SND Lm)))`;;

let beal_lm_pi = new_definition
 `beal_lm_pi (Lm:beal_lm) = SND(SND(SND(SND Lm)))`;;

(* The validity predicate of a local model *)
let beal_lm_local_model = new_definition
 `beal_lm_local_model (p:num) (Lm:beal_lm) <=>
    prime p /\
    beal_cone_price_model (beal_lm_pm Lm) /\
    ring_char (beal_cone_pm_ring (beal_lm_pm Lm)) = 0 /\
    beal_cone_pm_av (beal_lm_pm Lm)
      (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p) < &1 /\
    (?h. ring_homomorphism
           (algebraic_numbers,beal_cone_pm_ring (beal_lm_pm Lm)) h) /\
    (beal_lm_o Lm) subring_of (beal_cone_pm_ring (beal_lm_pm Lm)) /\
    beal_lm_o Lm SUBSET beal_cone_pm_int (beal_lm_pm Lm) /\
    (!x. x IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
         beal_cone_pm_av (beal_lm_pm Lm) x < &1
         ==> x IN beal_lm_o Lm) /\
    (!x. x IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
         beal_cone_pm_av (beal_lm_pm Lm) x <= &1 /\
         algebraic_over
           (subfield_generated (beal_cone_pm_ring (beal_lm_pm Lm)) {},
            beal_cone_pm_ring (beal_lm_pm Lm)) I x
         ==> x IN beal_lm_o Lm) /\
    (!i. (beal_lm_s Lm i) subring_of (beal_cone_pm_ring (beal_lm_pm Lm))) /\
    (!i. beal_lm_s Lm i SUBSET beal_lm_o Lm) /\
    (!x. (!n. x n IN beal_lm_o Lm)
         ==> eventually (\i. x (beal_lm_prec i) IN beal_lm_s Lm i)
                        beal_lm_u) /\
    (!i. FINITE (ring_carrier (beal_lm_r Lm i))) /\
    (!i. ring_homomorphism
           (subring_generated (beal_cone_pm_ring (beal_lm_pm Lm))
                              (beal_lm_s Lm i),
            beal_lm_r Lm i) (beal_lm_pi Lm i)) /\
    (!i y. y IN ring_carrier (beal_lm_r Lm i)
           ==> ?x. x IN beal_lm_s Lm i /\ beal_lm_pi Lm i x = y) /\
    (!i x. x IN beal_lm_s Lm i
           ==> (beal_lm_pi Lm i x = ring_0 (beal_lm_r Lm i) <=>
                beal_cone_pm_av (beal_lm_pm Lm) x <=
                beal_cone_pm_av (beal_lm_pm Lm)
                  (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)
                pow (beal_lm_prec i)))`;;

(* ------------------------------------------------------------------------- *)
(* The conditions and the typing facts of a local model.                     *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_PRIME = prove
 (`!p (Lm:beal_lm). beal_lm_local_model p Lm ==> prime p`,
  SIMP_TAC[beal_lm_local_model]);;

let BEAL_LM_PM = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm ==> beal_cone_price_model (beal_lm_pm Lm)`,
  SIMP_TAC[beal_lm_local_model]);;

let BEAL_LM_FIELD = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm
        ==> field (beal_cone_pm_ring (beal_lm_pm Lm))`,
  MESON_TAC[BEAL_LM_PM; BEAL_CONE_PM_FIELD]);;

let BEAL_LM_CHAR_ZERO = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm
        ==> ring_char (beal_cone_pm_ring (beal_lm_pm Lm)) = 0`,
  SIMP_TAC[beal_lm_local_model]);;

let BEAL_LM_AV_P_LT = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm
        ==> beal_cone_pm_av (beal_lm_pm Lm)
              (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p) < &1`,
  SIMP_TAC[beal_lm_local_model]);;

let BEAL_LM_HAS_QBAR = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm
        ==> ?h. ring_homomorphism
                  (algebraic_numbers,beal_cone_pm_ring (beal_lm_pm Lm)) h`,
  SIMP_TAC[beal_lm_local_model]);;

let BEAL_LM_O_SUBRING = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm
        ==> (beal_lm_o Lm) subring_of (beal_cone_pm_ring (beal_lm_pm Lm))`,
  SIMP_TAC[beal_lm_local_model]);;

let BEAL_LM_O_LE_INT = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm
        ==> beal_lm_o Lm SUBSET beal_cone_pm_int (beal_lm_pm Lm)`,
  SIMP_TAC[beal_lm_local_model]);;

let BEAL_LM_MEM_O_OF_LT = prove
 (`!p (Lm:beal_lm) x.
        beal_lm_local_model p Lm /\
        x IN ring_carrier (beal_cone_pm_ring (beal_lm_pm Lm)) /\
        beal_cone_pm_av (beal_lm_pm Lm) x < &1
        ==> x IN beal_lm_o Lm`,
  REWRITE_TAC[beal_lm_local_model] THEN SMT_TAC[]);;

let BEAL_LM_MEM_O_OF_ALG = prove
 (`!p (Lm:beal_lm) x.
        beal_lm_local_model p Lm /\
        beal_cone_pm_av (beal_lm_pm Lm) x <= &1 /\
        algebraic_over
          (subfield_generated (beal_cone_pm_ring (beal_lm_pm Lm)) {},
           beal_cone_pm_ring (beal_lm_pm Lm)) I x
        ==> x IN beal_lm_o Lm`,
  REWRITE_TAC[beal_lm_local_model] THEN SMT_TAC[algebraic_over]);;

let BEAL_LM_S_SUBRING = prove
 (`!p (Lm:beal_lm) i.
        beal_lm_local_model p Lm
        ==> (beal_lm_s Lm i) subring_of (beal_cone_pm_ring (beal_lm_pm Lm))`,
  SIMP_TAC[beal_lm_local_model]);;

(* The ring S i: its carrier *)
let BEAL_LM_S_CARRIER = prove
 (`!p (Lm:beal_lm) i.
        beal_lm_local_model p Lm
        ==> ring_carrier
              (subring_generated (beal_cone_pm_ring (beal_lm_pm Lm))
                                 (beal_lm_s Lm i)) =
            beal_lm_s Lm i`,
  MESON_TAC[BEAL_LM_S_SUBRING; CARRIER_SUBRING_GENERATED_SUBRING]);;

let BEAL_LM_S_LE_O = prove
 (`!p (Lm:beal_lm) i.
        beal_lm_local_model p Lm ==> beal_lm_s Lm i SUBSET beal_lm_o Lm`,
  SIMP_TAC[beal_lm_local_model]);;

let BEAL_LM_EVENTUALLY_MEM_S_SEQ = prove
 (`!p (Lm:beal_lm) x.
        beal_lm_local_model p Lm /\ (!n. x n IN beal_lm_o Lm)
        ==> eventually (\i. x (beal_lm_prec i) IN beal_lm_s Lm i) beal_lm_u`,
  REWRITE_TAC[beal_lm_local_model] THEN SMT_TAC[]);;

let BEAL_LM_FINITE = prove
 (`!p (Lm:beal_lm) i.
        beal_lm_local_model p Lm ==> FINITE (ring_carrier (beal_lm_r Lm i))`,
  SIMP_TAC[beal_lm_local_model]);;

(* pi i is a ring homomorphism from S i to R i *)
let BEAL_LM_PI = prove
 (`!p (Lm:beal_lm) i.
        beal_lm_local_model p Lm
        ==> ring_homomorphism
              (subring_generated (beal_cone_pm_ring (beal_lm_pm Lm))
                                 (beal_lm_s Lm i),
               beal_lm_r Lm i) (beal_lm_pi Lm i)`,
  SIMP_TAC[beal_lm_local_model]);;

let BEAL_LM_PI_SURJ = prove
 (`!p (Lm:beal_lm) i y.
        beal_lm_local_model p Lm /\ y IN ring_carrier (beal_lm_r Lm i)
        ==> ?x. x IN beal_lm_s Lm i /\ beal_lm_pi Lm i x = y`,
  REWRITE_TAC[beal_lm_local_model] THEN SMT_TAC[]);;

let BEAL_LM_PI_EQ_ZERO = prove
 (`!p (Lm:beal_lm) i x.
        beal_lm_local_model p Lm /\ x IN beal_lm_s Lm i
        ==> (beal_lm_pi Lm i x = ring_0 (beal_lm_r Lm i) <=>
             beal_cone_pm_av (beal_lm_pm Lm) x <=
             beal_cone_pm_av (beal_lm_pm Lm)
               (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)
             pow (beal_lm_prec i))`,
  REWRITE_TAC[beal_lm_local_model] THEN SMT_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Consequences: the lab scalars, the threshold, the reduction, the lift.    *)
(* ------------------------------------------------------------------------- *)

let BEAL_LM_MEM_O_OF_IS_INTEGRAL = prove
 (`!p (Lm:beal_lm) x.
        beal_lm_local_model p Lm /\
        integral_element
          (integer_ring,beal_cone_pm_ring (beal_lm_pm Lm))
          (ring_of_int (beal_cone_pm_ring (beal_lm_pm Lm))) x
        ==> x IN beal_lm_o Lm`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC BEAL_LM_MEM_O_OF_ALG THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP INTEGRAL_ELEMENT_IN_CARRIER) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_ARITH_ABV_LE_ONE_OF_IS_INTEGRAL THEN
    EXISTS_TAC `beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))` THEN
    ASM_MESON_TAC[BEAL_LM_PM; BEAL_CONE_PM_ULTRA];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_FIELD) THEN
  MP_TAC(ISPECL
   [`subfield_generated (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) {}`;
    `beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))`; `I:B->B`; `x:B`]
   INTEGRAL_OVER_FIELD_EQ_ALGEBRAIC) THEN
  ASM_REWRITE_TAC[FIELD_EXTENSION_SUBFIELD_GENERATED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL
   [`integer_ring`; `beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))`;
    `ring_of_int (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))`;
    `ring_carrier
       (subfield_generated (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) {})`;
    `x:B`] INTEGRAL_ELEMENT_OVER_SUBRING) THEN
  ASM_REWRITE_TAC[RING_HOMOMORPHISM_INTEGER_RING_OF_INT;
                  SUBRING_GENERATED_BY_SUBFIELD_GENERATED] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `n:int` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL
   [`subfield_generated (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) {}`;
    `n:int`] RING_OF_INT) THEN
  REWRITE_TAC[RING_OF_INT_SUBFIELD_GENERATED]);;

let BEAL_LM_AV_LE_ONE = prove
 (`!p (Lm:beal_lm) x.
        beal_lm_local_model p Lm /\ x IN beal_lm_o Lm
        ==> beal_cone_pm_av (beal_lm_pm Lm) x <= &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BEAL_LM_O_LE_INT) THEN
  REWRITE_TAC[SUBSET; BEAL_CONE_PM_MEM_INT] THEN ASM_MESON_TAC[]);;

let BEAL_LM_AV_LE_ONE_OF_MEM = prove
 (`!p (Lm:beal_lm) i x.
        beal_lm_local_model p Lm /\ x IN beal_lm_s Lm i
        ==> beal_cone_pm_av (beal_lm_pm Lm) x <= &1`,
  MESON_TAC[BEAL_LM_AV_LE_ONE; BEAL_LM_S_LE_O; SUBSET]);;

let BEAL_LM_EVENTUALLY_MEM_S = prove
 (`!p (Lm:beal_lm) x.
        beal_lm_local_model p Lm /\ x IN beal_lm_o Lm
        ==> eventually (\i. x IN beal_lm_s Lm i) beal_lm_u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `\n:num. (x:B)`]
    BEAL_LM_EVENTUALLY_MEM_S_SEQ) THEN
  ASM_REWRITE_TAC[]);;

let BEAL_LM_AV_P_POS = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm
        ==> &0 < beal_cone_pm_av (beal_lm_pm Lm)
                   (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NONARCHIMEDEAN_IMP_ABSOLUTE_VALUE o
    MATCH_MP BEAL_CONE_PM_ULTRA o MATCH_MP BEAL_LM_PM) THEN
  FIRST_ASSUM(MP_TAC o
    SPEC `ring_of_num (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) p` o
    CONJUNCT1 o GEN_REWRITE_RULE I [absolute_value]) THEN
  REWRITE_TAC[RING_OF_NUM; RING_OF_NUM_EQ_0] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP BEAL_LM_CHAR_ZERO) THEN
  REWRITE_TAC[DIVIDES_ZERO] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP PRIME_IMP_NZ o MATCH_MP BEAL_LM_PRIME) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let beal_lm_threshold = new_definition
 `beal_lm_threshold (p:num) (Lm:beal_lm) (i:(B)beal_lm_iota) =
    beal_cone_pm_av (beal_lm_pm Lm)
      (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)
    pow (beal_lm_prec i)`;;

let BEAL_LM_THRESHOLD_POS = prove
 (`!p (Lm:beal_lm) i.
        beal_lm_local_model p Lm ==> &0 < beal_lm_threshold p Lm i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_threshold] THEN
  MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC BEAL_LM_AV_P_POS THEN
  ASM_REWRITE_TAC[]);;

let BEAL_LM_THRESHOLD_LT = prove
 (`!p (Lm:beal_lm) i.
        beal_lm_local_model p Lm ==> beal_lm_threshold p Lm i < &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_threshold] THEN
  MATCH_MP_TAC REAL_POW_1_LT THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_AV_P_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_AV_P_LT) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MP_TAC(ISPEC `i:(B)beal_lm_iota` BEAL_LM_PREC_POS) THEN ARITH_TAC);;

let BEAL_LM_TENDSTO_THRESHOLD = prove
 (`!p (Lm:beal_lm).
        beal_lm_local_model p Lm
        ==> (beal_lm_threshold p Lm ---> &0) beal_lm_u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_AV_P_POS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP BEAL_LM_AV_P_LT) THEN
  REWRITE_TAC[tendsto_real; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))
       (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p)`; `e:real`]
   REAL_ARCH_POW_INV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MP_TAC(ISPECL [`N:num`; `{}:(num->B)->bool`] BEAL_LM_EVENTUALLY_GE_MEM) THEN
  REWRITE_TAC[FINITE_EMPTY; EMPTY_SUBSET] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EVENTUALLY_MONO) THEN
  X_GEN_TAC `i:(B)beal_lm_iota` THEN REWRITE_TAC[beal_lm_threshold] THEN
  DISCH_TAC THEN REWRITE_TAC[REAL_ABS_POW] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < a ==> abs a = a`] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC
   `beal_cone_pm_av (beal_lm_pm (Lm:beal_lm))
      (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) p) pow N` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let BEAL_LM_PI_EQ_IFF = prove
 (`!p (Lm:beal_lm) i x y.
        beal_lm_local_model p Lm /\
        x IN beal_lm_s Lm i /\ y IN beal_lm_s Lm i
        ==> (beal_lm_pi Lm i x = beal_lm_pi Lm i y <=>
             beal_cone_pm_av (beal_lm_pm Lm)
               (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm)) x y) <=
             beal_lm_threshold p Lm i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_S_SUBRING) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_S_CARRIER) THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:(B)beal_lm_iota` o MATCH_MP BEAL_LM_PI) THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`;
    `ring_sub (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) x y`]
   BEAL_LM_PI_EQ_ZERO) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
  REWRITE_TAC[GSYM beal_lm_threshold] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`] o
    MATCH_MP RING_HOMOMORPHISM_SUB) THEN
  ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC RING_SUB_EQ_0 THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ring_homomorphism]) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[]);;

(* A tactic for the proofs below (goal with the assumption                   *)
(* beal_lm_local_model p Lm and the variable i): adds to the assumptions     *)
(* that S i is a subring and the clauses of the homomorphism pi i on S i.    *)
let BEAL_LM_STAGE_TAC =
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_S_SUBRING) THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:(B)beal_lm_iota` o MATCH_MP BEAL_LM_PI) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[ring_homomorphism;
    MATCH_MP BEAL_LM_S_CARRIER th; CONJUNCT2 SUBRING_GENERATED]) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN STRIP_TAC;;

(* The reduction of general elements, 0 outside S i *)
let beal_lm_red = new_definition
 `beal_lm_red (Lm:beal_lm) (i:(B)beal_lm_iota) (x:B) =
    if x IN beal_lm_s Lm i then beal_lm_pi Lm i x
    else ring_0 (beal_lm_r Lm i)`;;

(* Typing of the reduction: its value is in R i, for every x *)
let BEAL_LM_RED = prove
 (`!p (Lm:beal_lm) i x.
        beal_lm_local_model p Lm
        ==> beal_lm_red Lm i x IN ring_carrier (beal_lm_r Lm i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[beal_lm_red] THEN
  COND_CASES_TAC THEN REWRITE_TAC[RING_0] THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:(B)beal_lm_iota` o MATCH_MP BEAL_LM_PI) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[ring_homomorphism;
    MATCH_MP BEAL_LM_S_CARRIER th]) THEN
  ASM SET_TAC[]);;

let BEAL_LM_RED_OF_MEM = prove
 (`!(Lm:beal_lm) i x.
        x IN beal_lm_s Lm i ==> beal_lm_red Lm i x = beal_lm_pi Lm i x`,
  SIMP_TAC[beal_lm_red]);;

let BEAL_LM_RED_EQ_IFF = prove
 (`!p (Lm:beal_lm) i x y.
        beal_lm_local_model p Lm /\
        x IN beal_lm_s Lm i /\ y IN beal_lm_s Lm i
        ==> (beal_lm_red Lm i x = beal_lm_red Lm i y <=>
             beal_cone_pm_av (beal_lm_pm Lm)
               (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm)) x y) <=
             beal_lm_threshold p Lm i)`,
  SIMP_TAC[BEAL_LM_RED_OF_MEM; BEAL_LM_PI_EQ_IFF]);;

let BEAL_LM_RED_ZERO = prove
 (`!p (Lm:beal_lm) i.
        beal_lm_local_model p Lm
        ==> beal_lm_red Lm i (ring_0 (beal_cone_pm_ring (beal_lm_pm Lm))) =
            ring_0 (beal_lm_r Lm i)`,
  REPEAT STRIP_TAC THEN BEAL_LM_STAGE_TAC THEN
  ASM_SMT_TAC[beal_lm_red; IN_SUBRING_0]);;

let BEAL_LM_RED_ONE = prove
 (`!p (Lm:beal_lm) i.
        beal_lm_local_model p Lm
        ==> beal_lm_red Lm i (ring_1 (beal_cone_pm_ring (beal_lm_pm Lm))) =
            ring_1 (beal_lm_r Lm i)`,
  REPEAT STRIP_TAC THEN BEAL_LM_STAGE_TAC THEN
  ASM_SMT_TAC[beal_lm_red; IN_SUBRING_1]);;

let BEAL_LM_RED_ADD = prove
 (`!p (Lm:beal_lm) i x y.
        beal_lm_local_model p Lm /\
        x IN beal_lm_s Lm i /\ y IN beal_lm_s Lm i
        ==> beal_lm_red Lm i
              (ring_add (beal_cone_pm_ring (beal_lm_pm Lm)) x y) =
            ring_add (beal_lm_r Lm i)
              (beal_lm_red Lm i x) (beal_lm_red Lm i y)`,
  REPEAT STRIP_TAC THEN BEAL_LM_STAGE_TAC THEN
  ASM_SIMP_TAC[beal_lm_red; IN_SUBRING_ADD]);;

let BEAL_LM_RED_MUL = prove
 (`!p (Lm:beal_lm) i x y.
        beal_lm_local_model p Lm /\
        x IN beal_lm_s Lm i /\ y IN beal_lm_s Lm i
        ==> beal_lm_red Lm i
              (ring_mul (beal_cone_pm_ring (beal_lm_pm Lm)) x y) =
            ring_mul (beal_lm_r Lm i)
              (beal_lm_red Lm i x) (beal_lm_red Lm i y)`,
  REPEAT STRIP_TAC THEN BEAL_LM_STAGE_TAC THEN
  ASM_SIMP_TAC[beal_lm_red; IN_SUBRING_MUL]);;

let BEAL_LM_RED_SUB = prove
 (`!p (Lm:beal_lm) i x y.
        beal_lm_local_model p Lm /\
        x IN beal_lm_s Lm i /\ y IN beal_lm_s Lm i
        ==> beal_lm_red Lm i
              (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm)) x y) =
            ring_sub (beal_lm_r Lm i)
              (beal_lm_red Lm i x) (beal_lm_red Lm i y)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_S_SUBRING) THEN
  SUBGOAL_THEN
   `ring_sub (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) x y IN
    beal_lm_s Lm i`
  ASSUME_TAC THENL [ASM_MESON_TAC[IN_SUBRING_SUB]; ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_lm_red] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `y:B`] o
    MATCH_MP RING_HOMOMORPHISM_SUB o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_PI) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_LM_S_CARRIER th]) THEN
  ASM_REWRITE_TAC[RING_SUB_SUBRING_GENERATED]);;

let BEAL_LM_RED_POW = prove
 (`!p (Lm:beal_lm) i x n.
        beal_lm_local_model p Lm /\ x IN beal_lm_s Lm i
        ==> beal_lm_red Lm i
              (ring_pow (beal_cone_pm_ring (beal_lm_pm Lm)) x n) =
            ring_pow (beal_lm_r Lm i) (beal_lm_red Lm i x) n`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_S_SUBRING) THEN
  SUBGOAL_THEN
   `ring_pow (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm))) x n IN
    beal_lm_s Lm i`
  ASSUME_TAC THENL [ASM_MESON_TAC[IN_SUBRING_POW]; ALL_TAC] THEN
  ASM_REWRITE_TAC[beal_lm_red] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`x:B`; `n:num`] o
    MATCH_MP RING_HOMOMORPHISM_POW o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_PI) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_LM_S_CARRIER th]) THEN
  ASM_REWRITE_TAC[RING_POW_SUBRING_GENERATED]);;

let BEAL_LM_RED_NAT_CAST = prove
 (`!p (Lm:beal_lm) i n.
        beal_lm_local_model p Lm
        ==> beal_lm_red Lm i
              (ring_of_num (beal_cone_pm_ring (beal_lm_pm Lm)) n) =
            ring_of_num (beal_lm_r Lm i) n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`subring_generated (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))
       (beal_lm_s Lm i)`; `n:num`] RING_OF_NUM) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP BEAL_LM_S_CARRIER th]) THEN
  REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED] THEN
  SIMP_TAC[beal_lm_red] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o
    MATCH_MP RING_HOMOMORPHISM_RING_OF_NUM o SPEC `i:(B)beal_lm_iota` o
    MATCH_MP BEAL_LM_PI) THEN
  REWRITE_TAC[RING_OF_NUM_SUBRING_GENERATED]);;

let BEAL_LM_LIFT_AUX = prove
 (`!p (Lm:beal_lm) i x.
        beal_lm_local_model p Lm /\ x IN ring_carrier (beal_lm_r Lm i)
        ==> ?y. y IN beal_lm_s Lm i /\
                beal_lm_red Lm i y = x /\
                (x = ring_0 (beal_lm_r Lm i)
                 ==> y = ring_0 (beal_cone_pm_ring (beal_lm_pm Lm)))`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `x = ring_0 (beal_lm_r (Lm:beal_lm) i)` THENL
   [EXISTS_TAC `ring_0 (beal_cone_pm_ring (beal_lm_pm (Lm:beal_lm)))` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_SMT_TAC[BEAL_LM_RED_ZERO; BEAL_LM_S_SUBRING; IN_SUBRING_0];
    MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `x:idx`]
      BEAL_LM_PI_SURJ) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    SIMP_TAC[BEAL_LM_RED_OF_MEM]]);;

(* The chosen lift to the lab integers *)
let beal_lm_lift = new_definition
 `beal_lm_lift (Lm:beal_lm) (i:(B)beal_lm_iota) (x:idx) =
    @y. y IN beal_lm_s Lm i /\
        beal_lm_red Lm i y = x /\
        (x = ring_0 (beal_lm_r Lm i)
         ==> y = ring_0 (beal_cone_pm_ring (beal_lm_pm Lm)))`;;

let BEAL_LM_LIFT_MEM = prove
 (`!p (Lm:beal_lm) i x.
        beal_lm_local_model p Lm /\ x IN ring_carrier (beal_lm_r Lm i)
        ==> beal_lm_lift Lm i x IN beal_lm_s Lm i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SELECT_RULE o MATCH_MP BEAL_LM_LIFT_AUX) THEN
  REWRITE_TAC[GSYM beal_lm_lift] THEN SIMP_TAC[]);;

let BEAL_LM_LIFT_AV = prove
 (`!p (Lm:beal_lm) i x.
        beal_lm_local_model p Lm /\ x IN ring_carrier (beal_lm_r Lm i)
        ==> beal_cone_pm_av (beal_lm_pm Lm) (beal_lm_lift Lm i x) <= &1`,
  MESON_TAC[BEAL_LM_LIFT_MEM; BEAL_LM_AV_LE_ONE_OF_MEM]);;

let BEAL_LM_RED_LIFT = prove
 (`!p (Lm:beal_lm) i x.
        beal_lm_local_model p Lm /\ x IN ring_carrier (beal_lm_r Lm i)
        ==> beal_lm_red Lm i (beal_lm_lift Lm i x) = x`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SELECT_RULE o MATCH_MP BEAL_LM_LIFT_AUX) THEN
  REWRITE_TAC[GSYM beal_lm_lift] THEN SIMP_TAC[]);;

let BEAL_LM_LIFT_RED_SUB = prove
 (`!p (Lm:beal_lm) i x.
        beal_lm_local_model p Lm /\ x IN beal_lm_s Lm i
        ==> beal_cone_pm_av (beal_lm_pm Lm)
              (ring_sub (beal_cone_pm_ring (beal_lm_pm Lm))
                 (beal_lm_lift Lm i (beal_lm_red Lm i x)) x) <=
            beal_lm_threshold p Lm i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`; `x:B`]
    BEAL_LM_RED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`p:num`; `Lm:beal_lm`; `i:(B)beal_lm_iota`;
    `beal_lm_lift (Lm:beal_lm) i (beal_lm_red Lm i x)`; `x:B`]
   BEAL_LM_RED_EQ_IFF) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[BEAL_LM_LIFT_MEM]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_MESON_TAC[BEAL_LM_RED_LIFT]);;

type_invention_error := false;;
