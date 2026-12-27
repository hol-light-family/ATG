(* ========================================================================= *)
(* The fee of a single cut and the SHADOW LEMMA (BEAL_STAP_EXISTS_CAST): for *)
(* a vector f of integers of a number field with coordinates of bounded      *)
(* logarithmic size there is an extension of the environment by fresh box    *)
(* variables of type beal_cut_j c such that the difference of f and the box  *)
(* value is supplied exactly on beal_cut_j c to depth H, at the price of     *)
(* twice the fee.                                                            *)
(*                                                                           *)
(*   beal_stap_fee n H D R l         the fee: n counts integer coordinates,  *)
(*                                   H is depth, D bounds sector length, R   *)
(*                                   bounds initial log-radius, l is slack   *)
(*   BEAL_STAP_FEE_TENDSTO           the fee tends to 0 as l tends to        *)
(*                                   infinity                                *)
(*   BEAL_STAP_ABSORB, BEAL_STAP_FEE_BOUND   inequalities for the fee        *)
(*   BEAL_STAP_EXISTS_ONE            one step, on a sector st between        *)
(*                                   beal_cut_j c and si that shares an end  *)
(*                                   with si                                 *)
(*   BEAL_STAP_EXISTS_CAST           the shadow lemma                        *)
(*                                                                           *)
(* Encoding.                                                                 *)
(* - The slack is l; the limit at infinity of a real function of a real      *)
(*   variable is (f ---> &0) at_posinfinity.                                 *)
(* - The field is k:K ring with field k. An integral basis is, as in         *)
(*   Beal/beal_residue.ml and Beal/beal_sector_tap_box.ml, a pair            *)
(*   (n:num) (b:num->K) with free_basis (integer_ring,ring_of_integers k)    *)
(*   (ring_of_int k) n b; the coordinates are indexed by {q | q < n}; the    *)
(*   coordinate q of x is                                                    *)
(*   basis_coordinates (integer_ring,ring_of_integers k) (ring_of_int k) n b *)
(*   x q : int. (Beal/beal_sector_tap_box.ml writes the pair as (d,w); here  *)
(*   w is the sample variable of the world values \i w. .., so the basis is  *)
(*   (n,b) and the coordinate index is q.)                                   *)
(* - The index set of the vector is a finite set J:M->bool of any type M (as *)
(*   in Beal/beal_sector_tap_box.ml); the radii are r:M->real, used on J;    *)
(*   the vector is f:idx->M->K with f x j an integer for x in the carrier of *)
(*   A and j IN J. Statements for all j are for j IN J.                      *)
(* - That the function-valued f is typed on si is                            *)
(*   beal_cone_env_typed A si (\x. RESTRICTION J (f x)): two related         *)
(*   assignments have values that agree ON J (a HOL function is not          *)
(*   determined by its values on J).                                         *)
(* - The box is beal_stap_box J {q | q < n} (\j. r j + l), a finite nonempty *)
(*   set of idx (the carrier of the atom of the fresh variable); the value   *)
(*   of a box element x at j is beal_stap_box_val k J n b x j; the number of *)
(*   the coordinates as a real is &(CARD(J CROSS {q | q < n})).              *)
(* - Sectors are si, st; the ends of st are beal_cone_sector_lo st,          *)
(*   beal_cone_sector_hi st; the cut c has beal_cut_i c, beal_cut_j c.       *)
(* - The reading e of the conclusions: the witness carries beal_pc_read      *)
(*   inside the existential; the value z of the last conjunct is typed by    *)
(*   beal_pc_world_sees W e z (a reading is normalized), its components are  *)
(*   ixfst (z i w) and ixsnd (z i w); the difference is ring_sub k.          *)
(* - BEAL_STAP_EXISTS_CAST: the conclusion is the existence of an            *)
(*   environment B:beal_env with finite nonempty carrier; proj maps the      *)
(*   carrier of the product environment into the carrier of A by             *)
(*   BEAL_STAP_EXTENSION_MAP.                                                *)
(* Inputs: Beal/beal_sector_tap_basic.ml (BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT,   *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_ADD_EQ),                                        *)
(* Beal/beal_sector_tap_extension.ml (beal_stap_extension,                   *)
(* BEAL_STAP_EXTENSION_FRESH_TAP, BEAL_STAP_EXTENSION_COMP,                  *)
(* BEAL_STAP_EXTENSION_SEES_SUP), Beal/beal_sector_tap_box.ml (the box,      *)
(* BEAL_STAP_BOX_VAL_INJECTIVE, BEAL_STAP_BOX_VAL_BOUND,                     *)
(* BEAL_STAP_LOG_CARD_BOX_LE, BEAL_STAP_LOG_RANGE_SUB),                      *)
(* Beal/beal_sector_tap_site.ml (BEAL_STAP_EXISTS_SITE).                     *)
(* Proofs. BEAL_STAP_FEE_TENDSTO from exp(--l / 4) --> 0; BEAL_STAP_ABSORB   *)
(* from 1 + l/4 <= exp(l/4); BEAL_STAP_FEE_BOUND from BEAL_STAP_ABSORB by a  *)
(* chain of products; BEAL_STAP_EXISTS_ONE from BEAL_STAP_EXISTS_SITE with   *)
(* s = exp(l / 2), BEAL_STAP_EXTENSION_FRESH_TAP for the restricted          *)
(* difference, BEAL_STAP_FEE_BOUND with BEAL_STAP_LOG_CARD_BOX_LE and        *)
(* BEAL_STAP_LOG_RANGE_SUB, and the three lemmas below;                      *)
(* BEAL_STAP_EXISTS_CAST by two steps BEAL_STAP_EXISTS_ONE over the sector   *)
(* [lo (beal_cut_j c), hi (beal_cut_i c)], BEAL_STAP_EXTENSION_COMP and      *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_ADD_EQ.                                         *)
(* Lemmas: BEAL_STAP_CASTING_TYPED (the restricted difference is typed on    *)
(* the product with an atom of a smaller sector), BEAL_STAP_CASTING_INJ (the *)
(* box variable is recovered from the difference, by                         *)
(* BEAL_STAP_BOX_VAL_INJECTIVE), BEAL_STAP_CASTING_SUPPLY (the difference is *)
(* supplied exactly in every world that sees the fresh tap, by               *)
(* BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT).                                         *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "Beal/pbeal_prelude.ml";;
needs "Beal/beal_prelude.ml";;
needs "Beal/beal_sector_tap_basic.ml";;
needs "Beal/beal_sector_tap_extension.ml";;
needs "Beal/beal_sector_tap_box.ml";;
needs "Beal/beal_sector_tap_site.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The fee of a single cut.                                                  *)
(* ------------------------------------------------------------------------- *)

(* The fee: n counts integer coordinates, H is depth, D bounds sector        *)
(* length, R bounds initial log-radius, l is slack                           *)
let beal_stap_fee = new_definition
 `beal_stap_fee (n:real) (H:real) (D:real) (R:real) (l:real) =
    H * n * (R + &14 + &4 * D) * exp(--l / &4)`;;

let BEAL_STAP_FEE_TENDSTO = prove
 (`!n H D R. ((\l. beal_stap_fee n H D R l) ---> &0) at_posinfinity`,
  REPEAT GEN_TAC THEN REWRITE_TAC[beal_stap_fee] THEN
  REPEAT(MATCH_MP_TAC REALLIM_NULL_LMUL) THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `-- &4 * log e + &1` THEN ASM_SMT_TAC[REAL_EXP_POS_LT; EXP_LOG;
    REAL_EXP_MONO_LT]);;

let BEAL_STAP_ABSORB = prove
 (`!(D:real) (R:real) (l:real).
        &0 <= D /\ &0 <= R /\ &0 <= l
        ==> (&4 * (&1 + D) + (R + &2 * l + &2)) * inv(exp(l / &2)) <=
            (R + &14 + &4 * D) * exp(--l / &4)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `exp(--l / &4) = exp(l / &4) * inv(exp(l / &2))`
  SUBST1_TAC THENL
   [ASM_SMT_TAC[REAL_EXP_NEG; REAL_EXP_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  SIMP_TAC[REAL_LE_INV_EQ; REAL_EXP_POS_LE] THEN
  MP_TAC(SPEC `l / &4` REAL_EXP_LE_X) THEN
  SPEC_TAC(`exp(l / &4)`,`v:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(R + &14 + &4 * D) * (&1 + l / &4)` THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`R + &4 * D`; `l:real`] REAL_LE_MUL) THEN
    ASM_SMT_TAC[];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

let BEAL_STAP_FEE_BOUND = prove
 (`!(n:real) (H:real) (D:real) (R:real) (l:real) (w:real) (v:real)
    (x:real) (y:real).
        &0 <= n /\ &0 <= H /\ &0 <= D /\ &0 <= R /\ &0 <= l /\
        &0 <= w /\ &0 <= y /\
        w <= H * (&1 + exp(l / &2) * D) /\
        w <= v + H * inv(exp(l / &2)) /\
        y <= n * (R + &2 * l + &2) /\
        x <= y + n * (&4 * exp(--l))
        ==> w * x - v * y <= beal_stap_fee n H D R l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_STAP_ABSORB) THEN
  ASM_REWRITE_TAC[beal_stap_fee] THEN
  SUBGOAL_THEN `exp(--l) = inv(exp(l / &2)) * inv(exp(l / &2))`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))
  THENL
   [ASM_SMT_TAC[REAL_EXP_NEG; REAL_EXP_ADD];
    ALL_TAC] THEN
  MP_TAC(SPEC `l / &2` REAL_EXP_LE_X) THEN
  MP_TAC(SPEC `l / &2` REAL_EXP_POS_LT) THEN
  SPEC_TAC(`exp(--l / &4)`,`G:real`) THEN
  ABBREV_TAC `E = exp(l / &2)` THEN POP_ASSUM(K ALL_TAC) THEN
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < inv E /\ E * inv E = &1` MP_TAC THENL
   [ASM_SMT_TAC[REAL_LT_INV_EQ; REAL_MUL_RINV];
    ALL_TAC] THEN
  ABBREV_TAC `F' = inv E` THEN POP_ASSUM(K ALL_TAC) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `w * x - v * y <=
    (H * E * (&1 + D)) * (n * &4 * F' * F') + (H * F') * (n * (R + &2 * l + &2))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`w:real`; `x - y:real`; `n * &4 * F' * F'`]
      REAL_LE_LMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`w:real`; `H * E * (&1 + D)`; `n * &4 * F' * F'`]
      REAL_LE_RMUL) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL; REAL_LE_TRANS; REAL_LE_LMUL];
      ALL_TAC] THEN
    MP_TAC(SPECL [`w - v:real`; `H * F'`; `y:real`] REAL_LE_RMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`H * F'`; `y:real`; `n * (R + &2 * l + &2)`]
      REAL_LE_LMUL) THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REAL_ARITH
   `a <= b ==> b <= c ==> a <= c`)) THEN
  SUBGOAL_THEN
   `(H * E * (&1 + D)) * (n * &4 * F' * F') +
    (H * F') * (n * (R + &2 * l + &2)) =
    H * n * (&4 * (&1 + D) + (R + &2 * l + &2)) * F'`
  SUBST1_TAC THENL
   [UNDISCH_TAC `E * F' = &1` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  ASM_SMT_TAC[REAL_LE_LMUL]);;

(* ------------------------------------------------------------------------- *)
(* The shadow lemma.                                                         *)
(* ------------------------------------------------------------------------- *)

(* Lemmas for BEAL_STAP_EXISTS_ONE. The function tapped by the fresh         *)
(* reading is the RESTRICTED difference                                      *)
(*   \z. RESTRICTION J (\j. ring_sub k (f (ixfst z) j)                       *)
(*                                     (beal_stap_box_val k J n b (ixsnd z) j)) *)
(* (the form of BEAL_STAP_LOG_RANGE_SUB).                                    *)

(* It is typed on the product with an atom of a smaller sector               *)
let BEAL_STAP_CASTING_TYPED = prove
 (`!(k:K ring) A (J:M->bool) (n:num) (b:num->K) si st (Y:idx->bool)
    (f:idx->M->K).
        beal_cone_sector_le st si /\
        beal_cone_env_typed A si (\x. RESTRICTION J (f x))
        ==> beal_cone_env_typed
              (beal_cone_env_prod A (beal_cone_env_atom st Y)) si
              (\z. RESTRICTION J
                     (\j. ring_sub k (f (ixfst z) j)
                            (beal_stap_box_val k J n b (ixsnd z) j)))`,
  ASM_SMT_TAC[beal_cone_env_typed; BEAL_CONE_ENVIRONMENT_PROD_REL;
    BEAL_CONE_ENV_ATOM; FUN_EQ_THM; RESTRICTION]);;

(* The fresh variable is recovered from the difference                       *)
(* (BEAL_STAP_BOX_VAL_INJECTIVE)                                             *)
let BEAL_STAP_CASTING_INJ = prove
 (`!(k:K ring) (J:M->bool) (n:num) (b:num->K) rr (fx:M->K) y y'.
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n b /\
        FINITE J /\
        (!j. j IN J ==> fx j IN ring_carrier (ring_of_integers k)) /\
        y IN beal_stap_box J {q | q < n} rr /\
        y' IN beal_stap_box J {q | q < n} rr /\
        RESTRICTION J (\j. ring_sub k (fx j) (beal_stap_box_val k J n b y j)) =
        RESTRICTION J (\j. ring_sub k (fx j) (beal_stap_box_val k J n b y' j))
        ==> y = y'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`k:K ring`; `J:M->bool`; `n:num`; `b:num->K`; `rr:M->real`;
    `y:idx`; `y':idx`] BEAL_STAP_BOX_VAL_INJECTIVE) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C AP_THM `j:M`) THEN
  ASM_REWRITE_TAC[RESTRICTION] THEN
  MATCH_MP_TAC(RING_RULE
   `!r a u v:A.
      a IN ring_carrier r /\ u IN ring_carrier r /\ v IN ring_carrier r
      ==> ring_sub r a u = ring_sub r a v ==> u = v`) THEN
  ASM_SIMP_TAC[BEAL_RESIDUE_IN_FIELD; BEAL_STAP_BOX_VAL]);;

(* The difference is supplied exactly on beal_cut_j c to depth H in every    *)
(* world that sees the fresh tap                                             *)
let BEAL_STAP_CASTING_SUPPLY = prove
 (`!(L:beal_series) (k:K ring) A c (J:M->bool) (n:num) (b:num->K) si st p H
    (Y:idx->bool) (f:idx->M->K) W z j.
        beal_pc_series L /\ field k /\
        FINITE (beal_cone_env_carrier A) /\ ~(beal_cone_env_carrier A = {}) /\
        FINITE Y /\ ~(Y = {}) /\
        (!x j. x IN beal_cone_env_carrier A /\ j IN J
               ==> f x j IN ring_carrier (ring_of_integers k)) /\
        beal_cone_sector_le si (beal_cut_i c) /\
        beal_cone_sector_le st si /\
        beal_cone_sector_le (beal_cut_j c) st /\
        beal_cone_env_typed A si (\x. RESTRICTION J (f x)) /\
        (!r. r IN beal_cone_sector_set st ==> H <= beal_cone_temp r p) /\
        j IN J /\
        beal_pc_world_sees W
          (beal_pc_read_tap L
             (\i. beal_cone_env_prod A (beal_cone_env_atom st Y)) p
             (\i z. RESTRICTION J
                      (\j. ring_sub k (f (ixfst z) j)
                             (beal_stap_box_val k J n b (ixsnd z) j)))) z
        ==> beal_pc_world_has_tap_mod L k W c H 0
              (\i w. ring_sub k (f (ixfst (z i w)) j)
                       (beal_stap_box_val k J n b (ixsnd (z i w)) j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_STAP_CASTING_TYPED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `FINITE (beal_cone_env_carrier
              (beal_cone_env_prod A (beal_cone_env_atom st (Y:idx->bool)))) /\
    ~(beal_cone_env_carrier
        (beal_cone_env_prod A (beal_cone_env_atom st (Y:idx->bool))) = {}) /\
    (!u. u IN beal_cone_env_carrier
                (beal_cone_env_prod A (beal_cone_env_atom st (Y:idx->bool)))
         ==> ixfst u IN beal_cone_env_carrier A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM; TR_BASIC_IXPROD_EQ_EMPTY;
     TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  ABBREV_TAC
   `AB = beal_cone_env_prod A (beal_cone_env_atom st (Y:idx->bool))` THEN
  ABBREV_TAC
   `gg = \z:idx. RESTRICTION (J:M->bool)
           (\j. ring_sub (k:K ring) ((f:idx->M->K) (ixfst z) j)
                  (beal_stap_box_val k J n b (ixsnd z) j))` THEN
  SUBGOAL_THEN `beal_pc_envs (\i:I. (AB:beal_env))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[beal_pc_envs]; ALL_TAC] THEN
  BEAL_PC_NORMAL_TAC[] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `\i:I. (AB:beal_env)`; `p:real^2`;
    `\i:I. (gg:idx->M->K)`; `z:beal_val`] BEAL_PC_WORLD_SEES_TAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `W:beal_pc_world`; `\i:I. (AB:beal_env)`;
    `beal_cut_i c`; `z:beal_val`; `\i:I. (gg:idx->M->K)`]
   BEAL_PC_WORLD_ASSIGNS_TYPED) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[ALWAYS_EVENTUALLY; BEAL_CONE_ENV_TYPED_MONO];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(\(i:I) (w:beal_pc_samples).
        ring_sub (k:K ring) ((f:idx->M->K) (ixfst ((z:beal_val) i w)) j)
                 (beal_stap_box_val k J n b (ixsnd (z i w)) j)) =
    (\i w. (gg:idx->M->K) (z i w) j)`
  SUBST1_TAC THENL
   [EXPAND_TAC "gg" THEN ASM_REWRITE_TAC[RESTRICTION]; ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_OF_AT THEN
  EXISTS_TAC `p:real^2` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    EXPAND_TAC "gg" THEN ASM_SMT_TAC[RESTRICTION; RING_SUB; RING_OF_INTEGERS;
      BEAL_STAP_BOX_VAL; beal_pc_val];
    BEAL_PC_MAP_TAC[];
    BEAL_PC_MAP_TAC[];
    BEAL_PC_MAP_TAC[];
    ASM_SMT_TAC[beal_cone_sector_le]]);;

(* One step, on a sector st between beal_cut_j c and si that shares an end   *)
(* with si                                                                   *)
let BEAL_STAP_EXISTS_ONE = prove
 (`!(L:beal_series) (k:K ring) A c (J:M->bool) (n:num) (b:num->K) si st
    (H:real) (D:real) (R:real) (l:real) (r:M->real) (f:idx->M->K).
        beal_pc_series L /\ field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n b /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\
        (!x j. x IN beal_cone_env_carrier A /\ j IN J
               ==> f x j IN ring_carrier (ring_of_integers k)) /\
        beal_cone_sector_le si (beal_cut_i c) /\
        beal_cone_sector_le st si /\
        beal_cone_sector_le (beal_cut_j c) st /\
        (beal_cone_sector_lo st = beal_cone_sector_lo si \/
         beal_cone_sector_hi st = beal_cone_sector_hi si) /\
        beal_cone_sector_hi si - beal_cone_sector_lo si <= D /\
        &0 <= H /\ &0 <= R /\ &0 <= l /\
        beal_cone_env_typed A si (\x. RESTRICTION J (f x)) /\
        (!j. j IN J ==> &0 <= r j) /\
        (!j. j IN J ==> r j + l <= R + &2 * l) /\
        (!x j (q:num).
             x IN beal_cone_env_carrier A /\ j IN J /\ q < n
             ==> abs(real_of_int
                      (basis_coordinates (integer_ring,ring_of_integers k)
                         (ring_of_int k) n b (f x j) q))
                 <= exp(r j))
        ==> ?e. beal_pc_read L
                  (\i. beal_cone_env_prod A
                         (beal_cone_env_atom st
                            (beal_stap_box J {q | q < n} (\j. r j + l)))) e /\
                beal_stap_extension L A
                  (beal_cone_env_prod A
                     (beal_cone_env_atom st
                        (beal_stap_box J {q | q < n} (\j. r j + l))))
                  ixfst e
                  (beal_stap_fee (&(CARD(J CROSS {q | q < n}))) H D R l) /\
                !W z. beal_pc_world_sees W e z
                      ==> !j. j IN J
                              ==> beal_pc_world_has_tap_mod L k W c H 0
                                    (\i w. ring_sub k
                                             (f (ixfst (z i w)) j)
                                             (beal_stap_box_val k J n b
                                                (ixsnd (z i w)) j))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 10 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`si:beal_sector`; `st:beal_sector`; `H:real`;
                `exp(l / &2)`; `D:real`] BEAL_STAP_EXISTS_SITE) THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:real^2` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `bx = beal_stap_box (J:M->bool) {q:num | q < n} (\j. (r:M->real) j + l)` THEN
  SUBGOAL_THEN `FINITE (bx:idx->bool) /\ ~(bx = {})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "bx" THEN
    ASM_SIMP_TAC[BEAL_STAP_BOX_FINITE; BEAL_STAP_BOX_NONEMPTY;
                 FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  EXISTS_TAC
   `beal_pc_read_tap (L:beal_series)
      (\i. beal_cone_env_prod A (beal_cone_env_atom st bx)) p
      (\(i:I) (z:idx). RESTRICTION (J:M->bool)
          (\j. ring_sub (k:K ring) ((f:idx->M->K) (ixfst z) j)
                 (beal_stap_box_val k J n b (ixsnd z) j)))` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_TAP; beal_pc_envs; BEAL_CONE_ENV_PROD;
     BEAL_CONE_ENV_ATOM; TR_BASIC_IXPROD_EQ_EMPTY; TR_BASIC_FINITE_IXPROD];
    MATCH_MP_TAC BEAL_STAP_EXTENSION_FRESH_TAP THEN
    EXISTS_TAC `si:beal_sector` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC BEAL_STAP_CASTING_TYPED THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[TR_BASIC_IXPAIR] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:K ring`; `J:M->bool`; `n:num`; `b:num->K`;
        `\j. (r:M->real) j + l`; `(f:idx->M->K) x`; `y:idx`; `y':idx`]
       BEAL_STAP_CASTING_INJ) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC BEAL_STAP_FEE_BOUND THEN ASM_REWRITE_TAC[REAL_POS] THEN
      REPEAT CONJ_TAC THENL
       [MP_TAC(SPEC_ALL BEAL_CONE_SECTOR_LT) THEN
        ASM_REAL_ARITH_TAC;
        ASM_SMT_TAC[BEAL_CONE_SECTOR_WIDTH_NONNEG];
        ASM_SMT_TAC[LIB_RLOG_NONNEG; CARD_EQ_0];
        EXPAND_TAC "bx" THEN
        MP_TAC(ISPECL
         [`J:M->bool`; `{q:num | q < n}`; `\j. (r:M->real) j + l`;
          `R + &2 * l`] BEAL_STAP_LOG_CARD_BOX_LE) THEN
        ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN
        ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
        EXPAND_TAC "bx" THEN
        ASM_SIMP_TAC[BEAL_STAP_LOG_RANGE_SUB]]];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    X_GEN_TAC `j:M` THEN DISCH_TAC THEN
    MATCH_MP_TAC BEAL_STAP_CASTING_SUPPLY THEN
    ASM_SMT_TAC[]]);;

(* The shadow lemma. There is an extension with fresh box variables of type  *)
(* beal_cut_j c, whose difference from the original vector is supplied       *)
(* exactly on that sector to depth H. The ambient environment of the         *)
(* extension is a product of an unspecified environment and fresh box        *)
(* variables.                                                                *)
let BEAL_STAP_EXISTS_CAST = prove
 (`!(L:beal_series) (k:K ring) A c (J:M->bool) (n:num) (b:num->K)
    (H:real) (D:real) (R:real) (l:real) (r:M->real) (f:idx->M->K).
        beal_pc_series L /\ field k /\
        free_basis (integer_ring,ring_of_integers k) (ring_of_int k) n b /\
        FINITE (beal_cone_env_carrier A) /\
        ~(beal_cone_env_carrier A = {}) /\
        FINITE J /\
        (!x j. x IN beal_cone_env_carrier A /\ j IN J
               ==> f x j IN ring_carrier (ring_of_integers k)) /\
        beal_cone_sector_hi (beal_cut_i c) -
        beal_cone_sector_lo (beal_cut_i c) <= D /\
        &0 <= H /\ &0 <= R /\ &0 <= l /\
        beal_cone_env_typed A (beal_cut_i c) (\x. RESTRICTION J (f x)) /\
        (!j. j IN J ==> &0 <= r j) /\
        (!j. j IN J ==> r j <= R) /\
        (!x j (q:num).
             x IN beal_cone_env_carrier A /\ j IN J /\ q < n
             ==> abs(real_of_int
                      (basis_coordinates (integer_ring,ring_of_integers k)
                         (ring_of_int k) n b (f x j) q))
                 <= exp(r j))
        ==> ?B e proj.
                FINITE (beal_cone_env_carrier B) /\
                ~(beal_cone_env_carrier B = {}) /\
                beal_pc_read L
                  (\i. beal_cone_env_prod B
                         (beal_cone_env_atom (beal_cut_j c)
                            (beal_stap_box J {q | q < n}
                                           (\j. r j + l + l)))) e /\
                beal_stap_extension L A
                  (beal_cone_env_prod B
                     (beal_cone_env_atom (beal_cut_j c)
                        (beal_stap_box J {q | q < n} (\j. r j + l + l))))
                  proj e
                  (&2 * beal_stap_fee (&(CARD(J CROSS {q | q < n}))) H D R l) /\
                !W z. beal_pc_world_sees W e z
                      ==> !j. j IN J
                              ==> beal_pc_world_has_tap_mod L k W c H 0
                                    (\i w. ring_sub k
                                             (f (proj (z i w)) j)
                                             (beal_stap_box_val k J n b
                                                (ixsnd (z i w)) j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL BEAL_CUT_LE) THEN
  REWRITE_TAC[BEAL_CONE_SECTOR_LE_IFF] THEN STRIP_TAC THEN
  ABBREV_TAC
   `st = beal_cone_sector_mk (beal_cone_sector_lo (beal_cut_j c))
                             (beal_cone_sector_hi (beal_cut_i c))` THEN
  SUBGOAL_THEN
   `beal_cone_sector_lo st = beal_cone_sector_lo (beal_cut_j c) /\
    beal_cone_sector_hi st = beal_cone_sector_hi (beal_cut_i c)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_SECTOR_MK; BEAL_CONE_SECTOR_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_cone_sector_le st (beal_cut_i c) /\
    beal_cone_sector_le (beal_cut_j c) st`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[BEAL_CONE_SECTOR_LE_IFF; REAL_LE_REFL]; ALL_TAC] THEN
  MP_TAC(INST [`beal_cut_i c`,`si:beal_sector`]
   (SPEC_ALL BEAL_STAP_EXISTS_ONE)) THEN
  ASM_REWRITE_TAC[BEAL_CONE_SECTOR_LE_REFL] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e1:beal_probe` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `bx1 = beal_stap_box (J:M->bool) {q:num | q < n}
                        (\j. (r:M->real) j + l)` THEN
  SUBGOAL_THEN `FINITE (bx1:idx->bool) /\ ~(bx1 = {})` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "bx1" THEN
    ASM_SIMP_TAC[BEAL_STAP_BOX_FINITE; BEAL_STAP_BOX_NONEMPTY;
                 FINITE_NUMSEG_LT];
    ALL_TAC] THEN
  ABBREV_TAC `AB1 = beal_cone_env_prod A (beal_cone_env_atom st bx1)` THEN
  SUBGOAL_THEN
   `FINITE (beal_cone_env_carrier AB1) /\
    ~(beal_cone_env_carrier AB1 = {}) /\
    (!x. x IN beal_cone_env_carrier AB1
         ==> ixfst x IN beal_cone_env_carrier A /\ ixsnd x IN bx1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ENV_PROD; BEAL_CONE_ENV_ATOM; TR_BASIC_IXPROD_EQ_EMPTY;
     TR_BASIC_FINITE_IXPROD; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `k:K ring`; `AB1:beal_env`; `c:beal_cut`; `J:M->bool`;
    `n:num`; `b:num->K`; `st:beal_sector`; `beal_cut_j c`; `H:real`;
    `D:real`; `R:real`; `l:real`; `\j. (r:M->real) j + l`;
    `\z:idx. beal_stap_box_val (k:K ring) (J:M->bool) n b (ixsnd z)`]
   BEAL_STAP_EXISTS_ONE) THEN
  REWRITE_TAC[GSYM REAL_ADD_ASSOC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[BEAL_CONE_SECTOR_LE_REFL] THEN
    SIMP_TAC[BEAL_STAP_BOX_VAL] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      ASM_SMT_TAC[beal_cone_env_typed; BEAL_CONE_ENVIRONMENT_PROD_REL;
        BEAL_CONE_ENV_ATOM; BEAL_CONE_SECTOR_LE_REFL];
      ASM_SMT_TAC[];
      ASM_SMT_TAC[];
      MAP_EVERY X_GEN_TAC [`x:idx`; `j:M`; `q:num`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL
       [`k:K ring`; `J:M->bool`; `n:num`; `b:num->K`;
        `\j. (r:M->real) j + l`; `ixsnd (x:idx)`; `j:M`; `q:num`]
       BEAL_STAP_BOX_VAL_BOUND) THEN
      ASM_SMT_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC
   `bx2 = beal_stap_box (J:M->bool) {q:num | q < n}
                        (\j. (r:M->real) j + l + l)` THEN
  ABBREV_TAC
   `AB2 = beal_cone_env_prod AB1 (beal_cone_env_atom (beal_cut_j c) bx2)` THEN
  DISCH_THEN(X_CHOOSE_THEN `e2:beal_probe` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `beal_pc_envs (\i:I. (AB2:beal_env))` ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_ENVS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN beal_cone_env_carrier AB2
        ==> ixfst y IN beal_cone_env_carrier AB1`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_CONE_ENV_PROD; TR_BASIC_IXPROD_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `beal_pc_read (L:beal_series) (\i. AB2)
      (beal_pc_read_sup
         (beal_pc_read_comap L (\i. AB1) (\i. AB2) e1 (\i. ixfst)) e2)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[BEAL_PC_READ_SUP; BEAL_PC_READ_COMAP];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`AB1:beal_env`;
    `beal_pc_read_sup
       (beal_pc_read_comap (L:beal_series) (\i. AB1) (\i. AB2) e1
                           (\i. ixfst)) e2`;
    `\z:idx. ixfst (ixfst z)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_2] THEN
    ASM_SIMP_TAC[BEAL_STAP_EXTENSION_COMP];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`W:beal_pc_world`; `z:beal_val`] THEN
  ASM_SIMP_TAC[BEAL_STAP_EXTENSION_SEES_SUP] THEN STRIP_TAC THEN
  X_GEN_TAC `j:M` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`L:beal_series`; `\i:I. (AB2:beal_env)`; `e2:beal_probe`;
    `W:beal_pc_world`; `z:beal_val`] BEAL_PC_READ_NORMAL) THEN
  ASM_REWRITE_TAC[GSYM beal_pc_world_sees; beal_pc_val] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!(i:I) (w:beal_pc_samples).
        (f:idx->M->K) (ixfst (ixfst ((z:beal_val) i w))) j IN
        ring_carrier (ring_of_integers (k:K ring))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC BEAL_PC_WORLD_HAS_TAP_MOD_ADD_EQ THEN
  MAP_EVERY EXISTS_TAC
   [`\(i:I) (w:beal_pc_samples).
        ring_sub (k:K ring)
          ((f:idx->M->K) (ixfst (ixfst ((z:beal_val) i w))) j)
          (beal_stap_box_val k J n b (ixsnd (ixfst (z i w))) j)`;
    `\(i:I) (w:beal_pc_samples).
        ring_sub (k:K ring)
          (beal_stap_box_val k (J:M->bool) n b
             (ixsnd (ixfst ((z:beal_val) i w))) j)
          (beal_stap_box_val k J n b (ixsnd (z i w)) j)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    REPEAT GEN_TAC THEN MATCH_MP_TAC(RING_RULE
     `!r a u v:A.
        a IN ring_carrier r /\ u IN ring_carrier r /\ v IN ring_carrier r
        ==> ring_add r (ring_sub r a u) (ring_sub r u v) = ring_sub r a v`) THEN
    ASM_SIMP_TAC[BEAL_RESIDUE_IN_FIELD; BEAL_STAP_BOX_VAL]]);;

type_invention_error := false;;
