(* ------------------------------------------------------------------------- *)
(* Second cut of the tensor diagonal (phase B): canonical sparse             *)
(* serializations of charge vectors; the public summary of a row multiset    *)
(* (net charges, cardinality, exponent and its negative) and the public      *)
(* admissibility test; profiles of jobs (capsules: a key and a sorted        *)
(* packet list); executions of a job (sorted vectors of rows of its key      *)
(* presenting its summary); the factorization of the soup value over         *)
(* allowed profiles (TR_TENSOR_DIAGONAL_RECUT_STARTER_VAL_EQ); terminal      *)
(* words of jobs and the profile entropy bound                               *)
(* (TR_TENSOR_DIAGONAL_RECUT_STARTER_PROFILE_CARD).                          *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_soup.ml,               *)
(* Tensor/tr_tensor_diagonal_soup_fast.ml and                                *)
(* Tensor/tr_tensor_diagonal_jobs.ml):                                       *)
(* - Sparse vectors are functions num->C#int with the length n explicit.     *)
(*   tr_tensor_diagonal_recut_sparse_sorted takes the order as a rank        *)
(*   function ord : C->num (its use is the order of a codec, the order of    *)
(*   the tr_tensor_diagonal_codec_enc_nat values);                           *)
(*   TR_TENSOR_DIAGONAL_RECUT_SPARSE_EXISTS_SORTED asks ord injective on     *)
(*   the support. TR_TENSOR_DIAGONAL_RECUT_SPARSE_SORTED_UNIQUE concludes    *)
(*   equality below n.                                                       *)
(* - A starter is a record (soup, row codec, key codec, coordinate codec)    *)
(*   over the row, coordinate and key types (type                            *)
(*   (R,C,K)tr_tensor_diagonal_recut_starter), codecs with num bits (as in   *)
(*   Tensor/tr_tensor_diagonal_soup_fast.ml); validity                       *)
(*   tr_tensor_diagonal_recut_starter s A includes the validity of the       *)
(*   scale, of the soup, tr_tensor_diagonal_soup_small_a and                 *)
(*   tr_tensor_diagonal_soup_fast_data at tr_tensor_diagonal_recut_width s   *)
(*   and tr_tensor_diagonal_recut_fuel s. The scale is an explicit argument  *)
(*   of the definitions that use it. The three codecs are                    *)
(*   tr_tensor_diagonal_recut_starter_row_codec, _starter_key_codec,         *)
(*   _starter_coord_codec.                                                   *)
(* - The public coordinates are the set                                      *)
(*   tr_tensor_diagonal_recut_starter_public A of the type C + bool option;  *)
(*   tr_tensor_diagonal_recut_starter_hot is INR (SOME T). Packets, jobs,    *)
(*   profiles, vectors and states are sets                                   *)
(*   (tr_tensor_diagonal_recut_starter_packet, _starter_job,                 *)
(*   _starter_profile, _starter_vec, _starter_state): packets are pairs      *)
(*   (public coordinate, integer of the signed range), jobs the capsules of  *)
(*   tr_tensor_diagonal_recut_capsule with keys in the key set, packets as   *)
(*   above and index below tr_tensor_diagonal_recut_packet_limit s,          *)
(*   profiles the finite sets of jobs, vectors the functions on the numbers  *)
(*   below tr_tensor_diagonal_recut_block s with values NONE or SOME of a    *)
(*   row of the soup (cartesian_product).                                    *)
(* - tr_tensor_diagonal_recut_starter_admits quantifies over the public      *)
(*   set. tr_tensor_diagonal_recut_starter_allowed includes the typing of    *)
(*   the profile (finite set of jobs).                                       *)
(* - The orders of the codecs are the orders of the                          *)
(*   tr_tensor_diagonal_codec_enc_nat values:                                *)
(*   tr_tensor_diagonal_recut_starter_sorted uses that of the public codec,  *)
(*   tr_tensor_diagonal_recut_starter_ordered that of the option of the row  *)
(*   codec.                                                                  *)
(* - tr_tensor_diagonal_recut_starter_emit s j v does not depend on j (kept  *)
(*   as an argument for tr_tensor_diagonal_jobs_faithful);                   *)
(*   tr_tensor_diagonal_recut_starter_summary, _starter_net,                 *)
(*   _starter_temperature do not depend on the starter.                      *)
(* - tr_tensor_diagonal_recut_terminal s n is the explicit bijection (i,b)   *)
(*   to i tape + b (tape = tr_tensor_diagonal_recut_tape s), so              *)
(*   tr_tensor_diagonal_recut_starter_bits s A j t reads the packet          *)
(*   t DIV tape at bit t MOD tape.                                           *)
(* - The terminals are the set tr_tensor_diagonal_recut_Terminals s n        *)
(*   (capital T: tr_tensor_diagonal_recut_terminals s n is their number).    *)
(* - tr_tensor_diagonal_recut_once uses the all-false pid, RESTRICTION       *)
(*   (numbers below tr_tensor_diagonal_scale_L s) of F.                      *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 117 of 118 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_bound.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_arithmetic.ml";;
needs "Tensor/tr_tensor_diagonal_dsl_lift.ml";;
needs "Tensor/tr_tensor_diagonal_jobs.ml";;
needs "Tensor/tr_tensor_diagonal_soup_fast.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Canonical serialization of sparse vectors.                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_sparse_summary = new_definition
 `tr_tensor_diagonal_recut_sparse_summary n (f:num->C#int) =
    \c. isum {i:num | i < n} (\i. tr_tensor_diagonal_post_at (FST (f i)) (SND (f i)) c)`;;

let tr_tensor_diagonal_recut_sparse_sorted = new_definition
 `tr_tensor_diagonal_recut_sparse_sorted (ord:C->num) n (f:num->C#int) <=>
    (!i. i < n ==> ~(SND (f i) = &0)) /\
    (!i j. i < j /\ j < n ==> ord (FST (f i)) < ord (FST (f j)))`;;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_SORTED_INJ = prove
 (`!(ord:C->num) n f i j.
     tr_tensor_diagonal_recut_sparse_sorted ord n f /\ i < n /\ j < n /\ FST (f i) = FST (f j) ==> i = j`,
  ASM_SMT_TAC[tr_tensor_diagonal_recut_sparse_sorted]);;

let TR_TENSOR_DIAGONAL_RECUT_SPARSE_SORTED_READ = prove
 (`!(ord:C->num) n f i.
     tr_tensor_diagonal_recut_sparse_sorted ord n f /\ i < n
     ==> tr_tensor_diagonal_recut_sparse_summary n f (FST (f i)) = SND (f i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_sparse_summary; TR_TENSOR_DIAGONAL_POST_AT_APPLY] THEN
  TRANS_TAC EQ_TRANS `isum {j:num | j < n} (\j. if j = i then SND ((f:num->C#int) i) else &0)` THEN
  ASM_SMT_TAC[ISUM_EQ; TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_SORTED_INJ; ISUM_DELTA]);;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_SORTED_SUPPORT = prove
 (`!(ord:C->num) n f.
     tr_tensor_diagonal_recut_sparse_sorted ord n f
     ==> {a | ~(tr_tensor_diagonal_recut_sparse_summary n f a = &0)} = IMAGE (\i. FST (f i)) {i | i < n}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `a:C` THEN EQ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_sparse_summary; TR_TENSOR_DIAGONAL_POST_AT_APPLY] THEN
    MATCH_MP_TAC ISUM_EQ_0 THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_SPARSE_SORTED_READ;
      tr_tensor_diagonal_recut_sparse_sorted]]);;

let TR_TENSOR_DIAGONAL_RECUT_SPARSE_SORTED_LOAD_EQ = prove
 (`!(ord:C->num) n f.
     tr_tensor_diagonal_recut_sparse_sorted ord n f
     ==> tr_tensor_diagonal_load (tr_tensor_diagonal_recut_sparse_summary n f) = n`,
  ASM_SMT_TAC[tr_tensor_diagonal_load; TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_SORTED_SUPPORT;
    CARD_IMAGE_INJ; FINITE_NUMSEG_LT; CARD_NUMSEG_LT;
      TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_SORTED_INJ]);;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MONO_ENUM = prove
 (`!(a:num->num) b n.
     (!i j. i < j /\ j < n ==> a i < a j) /\ (!i j. i < j /\ j < n ==> b i < b j) /\
     IMAGE a {i | i < n} = IMAGE b {i | i < n}
     ==> !i. i < n ==> a i = b i`,
  MATCH_ACCEPT_TAC STRICTLY_INCREASING_IMAGE_EQ);;

let TR_TENSOR_DIAGONAL_RECUT_SPARSE_SORTED_UNIQUE = prove
 (`!(ord:C->num) n f g.
     tr_tensor_diagonal_recut_sparse_sorted ord n f /\ tr_tensor_diagonal_recut_sparse_sorted ord n g /\
     tr_tensor_diagonal_recut_sparse_summary n f = tr_tensor_diagonal_recut_sparse_summary n g
     ==> !i. i < n ==> f i = g i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (\i. FST ((f:num->C#int) i)) {i | i < n} = IMAGE (\i. FST ((g:num->C#int) i)) {i | i < n}`
    ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_SORTED_SUPPORT) THEN
    MP_TAC(ISPECL [`ord:C->num`; `n:num`; `g:num->C#int`] TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_SORTED_SUPPORT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> (ord:C->num) (FST ((f:num->C#int) i)) = ord (FST ((g:num->C#int) i))` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MONO_ENUM THEN
    ASM_SMT_TAC[tr_tensor_diagonal_recut_sparse_sorted; IMAGE_o; o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < n ==> FST ((f:num->C#int) i) = FST ((g:num->C#int) i)` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?k. k < n /\ FST ((g:num->C#int) i) = FST ((f:num->C#int) k)` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `IMAGE (\i. FST ((f:num->C#int) i)) {i | i < n} = IMAGE (\i. FST ((g:num->C#int) i)) {i | i < n}` THEN
      REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `FST ((g:num->C#int) i)`) THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_recut_sparse_sorted];
    ALL_TAC] THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_SPARSE_SORTED_READ]);;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_ENUM_SORTED = prove
 (`!(ord:C->num) n S.
     S HAS_SIZE n /\ (!x y. x IN S /\ y IN S /\ ord x = ord y ==> x = y)
     ==> ?g. (!i. i < n ==> g i IN S) /\ (!a. a IN S ==> ?i. i < n /\ g i = a) /\
             (!i j. i < j /\ j < n ==> ord (g i) < ord (g j))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE_CLAUSES];
    ALL_TAC] THEN
  X_GEN_TAC `S:C->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (S:C->bool) /\ ~(S = {})` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE_CLAUSES; HAS_SIZE];
    ALL_TAC] THEN
  MP_TAC(ISPEC `\k:num. ?a:C. a IN (S:C->bool) /\ (ord:C->num) a = k` num_MAX) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `a /\ (b ==> c) ==> (a <=> b) ==> c`) THEN CONJ_TAC THENL
   [CONJ_TAC THENL
     [ASM_SMT_TAC[];
      MP_TAC(ISPECL [`ord:C->num`; `S:C->bool`] FINITE_IMAGE) THEN ASM_REWRITE_TAC[num_FINITE;
        IN_IMAGE] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k0:num` (CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:C` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(S:C->bool) DELETE m`) THEN ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE; FINITE_DELETE; CARD_DELETE];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:num->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i. if i < n then (g:num->C) i else m` THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_RECUT_SPARSE_EXISTS_SORTED = prove
 (`!(ord:C->num) (q:C->int) n b.
     FINITE {a | ~(q a = &0)} /\
     (!a a'. ~(q a = &0) /\ ~(q a' = &0) /\ ord a = ord a' ==> a = a') /\
     tr_tensor_diagonal_load q = n /\ (!a. abs (q a) <= &2 pow b)
     ==> ?f. (!i. i < n ==> abs (SND (f i)) <= &2 pow b) /\
             tr_tensor_diagonal_recut_sparse_sorted ord n f /\
             tr_tensor_diagonal_recut_sparse_summary n f = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ord:C->num`; `n:num`; `{a:C | ~((q:C->int) a = &0)}`] TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_ENUM_SORTED) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[HAS_SIZE; tr_tensor_diagonal_load];
    ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(X_CHOOSE_THEN `g:num->C` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i. (g:num->C) i,(q:C->int) (g i)` THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_sparse_sorted] THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_recut_sparse_summary; TR_TENSOR_DIAGONAL_POST_AT_APPLY] THEN
  X_GEN_TAC `c:C` THEN ASM_CASES_TAC `(q:C->int) c = &0` THENL
   [ASM_SMT_TAC[ISUM_EQ_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:C` o check (fun th -> try fst(dest_const(fst(strip_comb(rand(snd(dest_forall(concl th))))))) = "?" with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
  TRANS_TAC EQ_TRANS `isum {i:num | i < n} (\i. if i = i0 then (q:C->int) c else &0)` THEN CONJ_TAC THENL
   [ASM_SMT_TAC[ISUM_EQ];
    ASM_REWRITE_TAC[ISUM_DELTA; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Budgets of the recut.                                                     *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_width = new_definition
 `tr_tensor_diagonal_recut_width s = tr_tensor_diagonal_scale_B s 1000`;;

let tr_tensor_diagonal_recut_fuel = new_definition
 `tr_tensor_diagonal_recut_fuel s = tr_tensor_diagonal_scale_B s (10 EXP 200)`;;

let tr_tensor_diagonal_recut_block = new_definition
 `tr_tensor_diagonal_recut_block s = tr_tensor_diagonal_scale_B s (10 EXP 950)`;;

let tr_tensor_diagonal_recut_packet_limit = new_definition
 `tr_tensor_diagonal_recut_packet_limit s = tr_tensor_diagonal_scale_B s (10 EXP 960)`;;

let tr_tensor_diagonal_recut_amount_fuel = new_definition
 `tr_tensor_diagonal_recut_amount_fuel s = tr_tensor_diagonal_scale_B s (10 EXP 220)`;;

let tr_tensor_diagonal_recut_quota = new_definition
 `tr_tensor_diagonal_recut_quota s =
    3 * (tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap))`;;

let tr_tensor_diagonal_recut_extra = new_recursive_definition option_RECURSION
 `(!(c:int) e ne. tr_tensor_diagonal_recut_extra c e ne NONE = c) /\
  (!(c:int) e ne bb. tr_tensor_diagonal_recut_extra c e ne (SOME bb) = if bb then e else ne)`;;

let tr_tensor_diagonal_recut_once = new_definition
 `tr_tensor_diagonal_recut_once s (v:C->int) (p:num->bool) =
    if p = RESTRICTION {i:num | i < tr_tensor_diagonal_scale_L s} (\i. F) then v else (\c. &0)`;;

let TR_TENSOR_DIAGONAL_RECUT_SUM_ONCE = prove
 (`!s (v:C->int) c.
     isum (tr_tensor_diagonal_scale_pid s) (\p. tr_tensor_diagonal_recut_once s v p c) = v c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_once; COND_RATOR; ISUM_DELTA;
    tr_tensor_diagonal_scale_pid; IN_ELIM_THM] THEN
  MESON_TAC[RESTRICTION_IN_EXTENSIONAL; IN]);;

(* ------------------------------------------------------------------------- *)
(* Starters and their public summaries.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_starter_INDUCT,tr_tensor_diagonal_recut_starter_RECURSION = define_type
 "tr_tensor_diagonal_recut_starter =
    tr_tensor_diagonal_recut_mk_starter ((A,B,C)tr_tensor_diagonal_soup)
      ((A->bool)#(num->bool)#(A->num->bool)) ((C->bool)#(num->bool)#(C->num->bool))
      ((B->bool)#(num->bool)#(B->num->bool))";;

let tr_tensor_diagonal_recut_starter_soup = define
 `tr_tensor_diagonal_recut_starter_soup
    (tr_tensor_diagonal_recut_mk_starter (S:diagonal_soup) rw ky cd) = S`;;

let tr_tensor_diagonal_recut_starter_row_codec = define
 `tr_tensor_diagonal_recut_starter_row_codec
    (tr_tensor_diagonal_recut_mk_starter (S:diagonal_soup) rw ky cd) = rw`;;

let tr_tensor_diagonal_recut_starter_key_codec = define
 `tr_tensor_diagonal_recut_starter_key_codec
    (tr_tensor_diagonal_recut_mk_starter (S:diagonal_soup) rw ky cd) = ky`;;

let tr_tensor_diagonal_recut_starter_coord_codec = define
 `tr_tensor_diagonal_recut_starter_coord_codec
    (tr_tensor_diagonal_recut_mk_starter (S:diagonal_soup) rw ky cd) = cd`;;

(* The type tr_tensor_diagonal_recut_starter with its variables R, C, K.     *)
new_type_abbrev("recut_starter",`:(R,C,K)tr_tensor_diagonal_recut_starter`);;

let tr_tensor_diagonal_recut_starter = new_definition
 `tr_tensor_diagonal_recut_starter s (A:recut_starter) <=>
    tr_tensor_diagonal_scale s /\
    tr_tensor_diagonal_soup (tr_tensor_diagonal_recut_starter_soup A) /\
    tr_tensor_diagonal_soup_small_a s (tr_tensor_diagonal_recut_starter_soup A) /\
    tr_tensor_diagonal_soup_fast_data s (tr_tensor_diagonal_recut_starter_soup A)
      (tr_tensor_diagonal_recut_width s) (tr_tensor_diagonal_recut_fuel s)
      (tr_tensor_diagonal_recut_starter_row_codec A) (tr_tensor_diagonal_recut_starter_key_codec A)
      (tr_tensor_diagonal_recut_starter_coord_codec A)`;;

let tr_tensor_diagonal_recut_starter_public = new_definition
 `tr_tensor_diagonal_recut_starter_public (A:recut_starter) =
    IMAGE INL (tr_tensor_diagonal_soup_Coord (tr_tensor_diagonal_recut_starter_soup A)) UNION
    IMAGE INR (:bool option)`;;

let tr_tensor_diagonal_recut_starter_public_row = new_definition
 `tr_tensor_diagonal_recut_starter_public_row (A:recut_starter) (r:R) =
    tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_soup_charge (tr_tensor_diagonal_recut_starter_soup A) r)
      (tr_tensor_diagonal_recut_extra (&1) (tr_tensor_diagonal_soup_exp (tr_tensor_diagonal_recut_starter_soup A) r)
         (--(tr_tensor_diagonal_soup_exp (tr_tensor_diagonal_recut_starter_soup A) r)))`;;

let tr_tensor_diagonal_recut_starter_offsets = new_definition
 `tr_tensor_diagonal_recut_starter_offsets s (A:recut_starter) =
    tr_tensor_diagonal_recut_extra (--(&(tr_tensor_diagonal_soup_cap (tr_tensor_diagonal_recut_starter_soup A))))
      (&0) (--(&(tr_tensor_diagonal_scale_D s)))`;;

let tr_tensor_diagonal_recut_starter_public_ext = new_definition
 `tr_tensor_diagonal_recut_starter_public_ext s (A:recut_starter) p bb =
    tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_soup_ext_charge (tr_tensor_diagonal_recut_starter_soup A) p bb)
      (tr_tensor_diagonal_recut_once s (tr_tensor_diagonal_recut_starter_offsets s A) p)`;;

let tr_tensor_diagonal_recut_starter_public_threshold = new_definition
 `tr_tensor_diagonal_recut_starter_public_threshold (A:recut_starter) =
    tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_soup_threshold (tr_tensor_diagonal_recut_starter_soup A))
      (\z:bool option. F)`;;

let tr_tensor_diagonal_recut_starter_hot = new_definition
 `tr_tensor_diagonal_recut_starter_hot = (INR (SOME T):C+bool option)`;;

let tr_tensor_diagonal_recut_starter_admits = new_definition
 `tr_tensor_diagonal_recut_starter_admits s (A:recut_starter) (x:(num->bool)->bool)
                 (q:C+bool option->int) <=>
    !a. a IN tr_tensor_diagonal_recut_starter_public A
        ==> q a + isum (tr_tensor_diagonal_scale_pid s)
                       (\p. tr_tensor_diagonal_recut_starter_public_ext s A p (x p) a)
            <= (if tr_tensor_diagonal_recut_starter_public_threshold A a then &1 else &0)`;;

let tr_tensor_diagonal_recut_starter_public_sum = new_definition
 `tr_tensor_diagonal_recut_starter_public_sum (A:recut_starter) (m:R->num) =
    tr_tensor_diagonal_jobs_total (tr_tensor_diagonal_recut_starter_public_row A) m`;;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_SUM_EQ = prove
 (`!(A:recut_starter) m.
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A)) m
     ==> tr_tensor_diagonal_recut_starter_public_sum A m =
         tr_tensor_diagonal_sum_elim (tr_tensor_diagonal_soup_charges (tr_tensor_diagonal_recut_starter_soup A) m)
           (tr_tensor_diagonal_recut_extra (&(tr_tensor_diagonal_mcard m))
              (tr_tensor_diagonal_soup_exponent (tr_tensor_diagonal_recut_starter_soup A) m)
              (--(tr_tensor_diagonal_soup_exponent (tr_tensor_diagonal_recut_starter_soup A) m)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_msupp (m:R->num))` ASSUME_TAC THENL
   [ASM_MESON_TAC[tr_tensor_diagonal_multiset]; ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_recut_starter_public_sum; tr_tensor_diagonal_jobs_total] THEN
  MATCH_MP_TAC sum_INDUCT THEN
  REWRITE_TAC[tr_tensor_diagonal_sum_elim; tr_tensor_diagonal_recut_starter_public_row] THEN CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_soup_charges];
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[tr_tensor_diagonal_recut_extra] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[tr_tensor_diagonal_misum; tr_tensor_diagonal_mcard; INT_MUL_RID;
        INT_OF_REAL_THM REAL_OF_NUM_SUM];
      X_GEN_TAC `bb:bool` THEN BOOL_CASES_TAC `bb:bool` THEN
      REWRITE_TAC[tr_tensor_diagonal_soup_exponent; tr_tensor_diagonal_misum; INT_MUL_RNEG;
        ISUM_NEG]]]);;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_FORALL_PUBLIC = prove
 (`!(A:recut_starter) P.
     (!a. a IN tr_tensor_diagonal_recut_starter_public A ==> P a) <=>
     (!c. c IN tr_tensor_diagonal_soup_Coord (tr_tensor_diagonal_recut_starter_soup A) ==> P (INL c)) /\
     P (INR NONE) /\ P (INR (SOME F)) /\ P (INR (SOME T))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_starter_public; IN_UNION; IN_IMAGE; IN_UNIV] THEN
  EQ_TAC THENL [MESON_TAC[]; STRIP_TAC] THEN
  X_GEN_TAC `a:C+bool option` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `bb:bool` SUBST1_TAC) (ISPEC `x:bool option` (cases "option")) THEN
  ASM_REWRITE_TAC[] THEN BOOL_CASES_TAC `bb:bool` THEN ASM_REWRITE_TAC[]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_ADMITS_IFF = prove
 (`!s (A:recut_starter) x q.
     tr_tensor_diagonal_recut_starter_admits s A x q <=>
     (!c. c IN tr_tensor_diagonal_soup_Coord (tr_tensor_diagonal_recut_starter_soup A)
          ==> q (INL c) + isum (tr_tensor_diagonal_scale_pid s)
                               (\p. tr_tensor_diagonal_soup_ext_charge (tr_tensor_diagonal_recut_starter_soup A) p (x p) c)
              <= (if tr_tensor_diagonal_soup_threshold (tr_tensor_diagonal_recut_starter_soup A) c then &1 else &0)) /\
     q (INR NONE) <= &(tr_tensor_diagonal_soup_cap (tr_tensor_diagonal_recut_starter_soup A)) /\
     q (INR (SOME F)) <= &(tr_tensor_diagonal_scale_D s) /\
     q tr_tensor_diagonal_recut_starter_hot <= &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_admits; TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_FORALL_PUBLIC] THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_public_ext; tr_tensor_diagonal_recut_starter_public_threshold;
              tr_tensor_diagonal_recut_starter_hot; tr_tensor_diagonal_sum_elim; TR_TENSOR_DIAGONAL_RECUT_SUM_ONCE;
              tr_tensor_diagonal_recut_starter_offsets; tr_tensor_diagonal_recut_extra] THEN
  REWRITE_TAC[INT_ARITH `!a b:int. a + --b <= &0 <=> a <= b`; INT_ADD_RID]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_VALID_IFF = prove
 (`!s (A:recut_starter) x m.
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A)) m
     ==> (tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_recut_starter_soup A) x m <=>
          tr_tensor_diagonal_recut_starter_admits s A x (tr_tensor_diagonal_recut_starter_public_sum A m))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_ADMITS_IFF; TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_SUM_EQ] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_soup_valid; tr_tensor_diagonal_sum_elim;
    tr_tensor_diagonal_recut_extra;
    tr_tensor_diagonal_recut_starter_hot]);;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_EMITS_SUPPORT = prove
 (`!(c:(C->bool)#(B->bool)#(C->B->bool)) w (U:X->bool) S k q u b.
     tr_tensor_diagonal_codec_emits c w U S k q /\ u IN U /\ ~(q u b = &0) ==> b IN tr_tensor_diagonal_codec_dom c`,
  ASM_SMT_TAC[tr_tensor_diagonal_codec_emits; tr_tensor_diagonal_codec_emissions;
    TR_TENSOR_DIAGONAL_POST_AT_APPLY; ISUM_EQ_0]);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_CHARGES_SUPPORT = prove
 (`!s (A:recut_starter) m.
     tr_tensor_diagonal_recut_starter s A /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A)) m
     ==> FINITE {c | ~(tr_tensor_diagonal_soup_charges (tr_tensor_diagonal_recut_starter_soup A) m c = &0)} /\
         {c | ~(tr_tensor_diagonal_soup_charges (tr_tensor_diagonal_recut_starter_soup A) m c = &0)} SUBSET
         tr_tensor_diagonal_soup_Coord (tr_tensor_diagonal_recut_starter_soup A)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter; tr_tensor_diagonal_soup_fast_data; tr_tensor_diagonal_soup] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `{c | ~(tr_tensor_diagonal_soup_charges (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) m c = &0)} SUBSET
                tr_tensor_diagonal_soup_Coord (tr_tensor_diagonal_recut_starter_soup A)` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `c:C` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_soup_charges; tr_tensor_diagonal_misum] THEN
    ASM_SMT_TAC[ISUM_EQ_0; tr_tensor_diagonal_multiset;
      TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_EMITS_SUPPORT];
    ASM_SMT_TAC[FINITE_SUBSET]]);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_UNIV_EXTRA = prove
 (`(:bool option) = {NONE, SOME T, SOME F}`,
  REWRITE_TAC[EXTENSION; IN_UNIV; IN_INSERT; NOT_IN_EMPTY] THEN
  ASM_SMT_TAC[option_INDUCT]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_LOAD_PUBLIC_SUM = prove
 (`!s (A:recut_starter) m.
     tr_tensor_diagonal_recut_starter s A /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A)) m
     ==> tr_tensor_diagonal_load (tr_tensor_diagonal_recut_starter_public_sum A m) <=
         tr_tensor_diagonal_load (tr_tensor_diagonal_soup_charges (tr_tensor_diagonal_recut_starter_soup A) m) + 3`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_SUM_EQ] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [rand(rator(rand(lhand w))); rand(rand(lhand w))]
    TR_TENSOR_DIAGONAL_LOAD_SUM_ELIM)) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_CHARGES_SUPPORT; FINITE_SUBSET;
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_UNIV_EXTRA; FINITE_INSERT; FINITE_EMPTY;
    TR_TENSOR_DIAGONAL_LOAD_LE_CARD; CARD_CLAUSES]);;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_BOUND1 = prove
 (`!s m. tr_tensor_diagonal_scale s /\ m <= tr_tensor_diagonal_scale_B s (10 EXP 950)
         ==> m * tr_tensor_diagonal_scale_B s (10 EXP 200) + 3 <= tr_tensor_diagonal_scale_B s (10 EXP 960) /\
             m * (tr_tensor_diagonal_scale_B s (10 EXP 200) * 2 EXP tr_tensor_diagonal_scale_B s (10 EXP 200)) <=
             2 EXP tr_tensor_diagonal_scale_B s (10 EXP 220) /\
             m * 2 EXP tr_tensor_diagonal_scale_B s (10 EXP 200) <= 2 EXP tr_tensor_diagonal_scale_B s (10 EXP 220) /\
             m <= 2 EXP tr_tensor_diagonal_scale_B s (10 EXP 220)`,
  REPEAT STRIP_TAC THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
    [ASSUME `m <= tr_tensor_diagonal_scale_B s (10 EXP 950)`] []);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_BOUNDS = prove
 (`!s (A:recut_starter) m.
     tr_tensor_diagonal_recut_starter s A /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A)) m /\
     ~(m = tr_tensor_diagonal_mempty) /\ tr_tensor_diagonal_mcard m <= tr_tensor_diagonal_recut_block s
     ==> 0 < tr_tensor_diagonal_load (tr_tensor_diagonal_recut_starter_public_sum A m) /\
         tr_tensor_diagonal_load (tr_tensor_diagonal_recut_starter_public_sum A m) <= tr_tensor_diagonal_recut_packet_limit s /\
         !a. abs (tr_tensor_diagonal_recut_starter_public_sum A m a) <= &2 pow tr_tensor_diagonal_recut_amount_fuel s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_recut_starter] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_recut_starter"
                     with Failure _ -> false)) THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_mcard (m:R->num)`] TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_BOUND1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[tr_tensor_diagonal_recut_block]; STRIP_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_CHARGES_SUPPORT) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_SUM_EQ] THEN
    W(fun (asl,w) -> MP_TAC(ISPEC (rand(rand w)) TR_TENSOR_DIAGONAL_LOAD_POS_IFF)) THEN ANTS_TAC THENL
     [ALL_TAC; DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `INR NONE:C+bool option` THEN
      REWRITE_TAC[tr_tensor_diagonal_sum_elim; tr_tensor_diagonal_recut_extra; INT_OF_NUM_EQ] THEN
      ASM_MESON_TAC[TR_TENSOR_DIAGONAL_SOUPL_MCARD_EQ_0]] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `IMAGE INL {c | ~(tr_tensor_diagonal_soup_charges (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) m c = &0)} UNION
                IMAGE INR (:bool option)` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE; TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_UNIV_EXTRA; FINITE_INSERT; FINITE_EMPTY];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_IMAGE; IN_UNIV] THEN
      MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[tr_tensor_diagonal_sum_elim; injectivity "sum"; distinctness "sum"] THEN
      MESON_TAC[]];
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `tr_tensor_diagonal_load (tr_tensor_diagonal_soup_charges (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) m) + 3` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_LOAD_PUBLIC_SUM]; ALL_TAC] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `tr_tensor_diagonal_mcard (m:R->num) * tr_tensor_diagonal_scale_B s (10 EXP 200) + 3` THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_recut_packet_limit; LE_ADD_RCANCEL] THEN
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_recut_starter_soup (A:recut_starter)`;
                   `tr_tensor_diagonal_recut_width s`; `tr_tensor_diagonal_recut_fuel s`;
                   `tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter)`;
                   `tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter)`;
                   `tr_tensor_diagonal_recut_starter_coord_codec (A:recut_starter)`; `m:R->num`]
      TR_TENSOR_DIAGONAL_SOUP_FAST_DATA_LOAD_CHARGES) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_recut_fuel];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_SUM_EQ;
      tr_tensor_diagonal_recut_amount_fuel; INT_OF_NUM_POW] THEN
    MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[tr_tensor_diagonal_sum_elim] THEN CONJ_TAC THENL
     [X_GEN_TAC `c:C` THEN MATCH_MP_TAC INT_LE_TRANS THEN
      EXISTS_TAC `&(tr_tensor_diagonal_mcard (m:R->num) * (tr_tensor_diagonal_scale_B s (10 EXP 200) *
                    2 EXP tr_tensor_diagonal_scale_B s (10 EXP 200))):int` THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LE] THEN
      MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_recut_starter_soup (A:recut_starter)`;
                     `tr_tensor_diagonal_recut_width s`; `tr_tensor_diagonal_recut_fuel s`;
                     `tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter)`;
                     `tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter)`;
                     `tr_tensor_diagonal_recut_starter_coord_codec (A:recut_starter)`;
                     `m:R->num`; `c:C`] TR_TENSOR_DIAGONAL_SOUP_FAST_DATA_CHARGES_BOUND) THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_recut_fuel];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs (tr_tensor_diagonal_soup_exponent (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) m) <=
                  &(2 EXP tr_tensor_diagonal_scale_B s (10 EXP 220))` ASSUME_TAC THENL
     [MATCH_MP_TAC INT_LE_TRANS THEN
      EXISTS_TAC `&(tr_tensor_diagonal_mcard (m:R->num) * 2 EXP tr_tensor_diagonal_scale_B s (10 EXP 200)):int` THEN
      ASM_REWRITE_TAC[INT_OF_NUM_LE] THEN
      MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `tr_tensor_diagonal_recut_starter_soup (A:recut_starter)`;
                     `tr_tensor_diagonal_recut_width s`; `tr_tensor_diagonal_recut_fuel s`;
                     `tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter)`;
                     `tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter)`;
                     `tr_tensor_diagonal_recut_starter_coord_codec (A:recut_starter)`;
                     `m:R->num`] TR_TENSOR_DIAGONAL_SOUP_FAST_DATA_EXPONENT_BOUND) THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_recut_fuel];
      ALL_TAC] THEN
    MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[tr_tensor_diagonal_recut_extra] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_LE];
      X_GEN_TAC `bb:bool` THEN BOOL_CASES_TAC `bb:bool` THEN ASM_REWRITE_TAC[INT_ABS_NEG]]]);;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_PUBLIC_SUM_EMPTY = prove
 (`!(A:recut_starter).
     tr_tensor_diagonal_recut_starter_public_sum A tr_tensor_diagonal_mempty = (\a. &0)`,
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_public_sum; tr_tensor_diagonal_jobs_total; tr_tensor_diagonal_misum;
              tr_tensor_diagonal_msupp; tr_tensor_diagonal_mempty; EMPTY_GSPEC; ISUM_CLAUSES]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_GROUPED_BOUND = prove
 (`!s (A:recut_starter) x m.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_recut_starter_soup A) x m
     ==> nsum (tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A))
              (\k. tr_tensor_diagonal_load
                     (tr_tensor_diagonal_recut_starter_public_sum A
                        (tr_tensor_diagonal_soup_group (tr_tensor_diagonal_recut_starter_soup A) m k)))
         <= tr_tensor_diagonal_recut_quota s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_recut_starter] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_recut_starter"
                     with Failure _ -> false)) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup
                  (A:recut_starter))) m` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_soup_valid]; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `3 * tr_tensor_diagonal_soup_sparsity (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) m` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[tr_tensor_diagonal_recut_quota; LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
    ASM_MESON_TAC[tr_tensor_diagonal_soup_small_a]] THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_sparsity; GSYM NSUM_LMUL] THEN
  MATCH_MP_TAC NSUM_LE THEN CONJ_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_soup]; ALL_TAC] THEN
  X_GEN_TAC `k:K` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ABBREV_TAC `g = tr_tensor_diagonal_soup_group (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) m k` THEN
  SUBGOAL_THEN `tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup
                  (A:recut_starter))) (g:R->num)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    UNDISCH_TAC `tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup
                  (A:recut_starter))) m` THEN
    REWRITE_TAC[tr_tensor_diagonal_multiset; tr_tensor_diagonal_soup_group; tr_tensor_diagonal_mfilter;
                tr_tensor_diagonal_msupp; SUBSET; IN_ELIM_THM] THEN
    ASM_SMT_TAC[FINITE_SUBSET];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_PUBLIC_SUM_EMPTY; TR_TENSOR_DIAGONAL_LOAD_ZERO] THEN ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `tr_tensor_diagonal_load (tr_tensor_diagonal_soup_charges (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) g) + 3` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_LOAD_PUBLIC_SUM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`; `g:R->num`]
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_CHARGES_SUPPORT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{c | c IN tr_tensor_diagonal_soup_Coord (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) /\
                     ~(tr_tensor_diagonal_soup_charges (tr_tensor_diagonal_recut_starter_soup A) g c = &0)} =
                {c | ~(tr_tensor_diagonal_soup_charges (tr_tensor_diagonal_recut_starter_soup A) g c = &0)}` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_load] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Profiles.                                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_starter_packet = new_definition
 `tr_tensor_diagonal_recut_starter_packet s (A:recut_starter) =
    tr_tensor_diagonal_recut_starter_public A CROSS tr_tensor_diagonal_signed (tr_tensor_diagonal_recut_amount_fuel s)`;;

let tr_tensor_diagonal_recut_starter_job = new_definition
 `tr_tensor_diagonal_recut_starter_job s (A:recut_starter) =
    tr_tensor_diagonal_recut_capsule (tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A))
      (tr_tensor_diagonal_recut_starter_packet s A) (tr_tensor_diagonal_recut_packet_limit s)`;;

let tr_tensor_diagonal_recut_starter_profile = new_definition
 `tr_tensor_diagonal_recut_starter_profile s (A:recut_starter) =
    {p | FINITE p /\ p SUBSET tr_tensor_diagonal_recut_starter_job s A}`;;

let tr_tensor_diagonal_recut_starter_summary = new_definition
 `tr_tensor_diagonal_recut_starter_summary (j:K#num#(num->(C+bool option)#int)) =
    tr_tensor_diagonal_recut_sparse_summary (tr_tensor_diagonal_recut_capsule_length j)
      (tr_tensor_diagonal_recut_capsule_packets j)`;;

let tr_tensor_diagonal_recut_starter_net = new_definition
 `tr_tensor_diagonal_recut_starter_net (p:K#num#(num->(C+bool option)#int)->bool) =
    \a. isum p (\j. tr_tensor_diagonal_recut_starter_summary j a)`;;

let tr_tensor_diagonal_recut_starter_temperature = new_definition
 `tr_tensor_diagonal_recut_starter_temperature (p:K#num#(num->(C+bool option)#int)->bool) =
    tr_tensor_diagonal_recut_starter_net p tr_tensor_diagonal_recut_starter_hot`;;

let tr_tensor_diagonal_recut_starter_allowed = new_definition
 `tr_tensor_diagonal_recut_starter_allowed s (A:recut_starter) x p <=>
    FINITE p /\ p SUBSET tr_tensor_diagonal_recut_starter_job s A /\
    tr_tensor_diagonal_jobs_distinct tr_tensor_diagonal_recut_capsule_key p /\
    tr_tensor_diagonal_recut_capsule_volume p <= tr_tensor_diagonal_recut_quota s /\
    tr_tensor_diagonal_recut_starter_admits s A x (tr_tensor_diagonal_recut_starter_net p)`;;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_TEMPERATURE_LE = prove
 (`!s (A:recut_starter) x p.
     tr_tensor_diagonal_recut_starter_allowed s A x p
     ==> tr_tensor_diagonal_recut_starter_temperature p <= &0`,
  ASM_SMT_TAC[tr_tensor_diagonal_recut_starter_allowed;
    tr_tensor_diagonal_recut_starter_temperature;
    TR_TENSOR_DIAGONAL_RECUT_STARTER_ADMITS_IFF]);;

let tr_tensor_diagonal_recut_starter_public_codec = new_definition
 `tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter) =
    tr_tensor_diagonal_codec_sum (tr_tensor_diagonal_recut_starter_coord_codec A)
      (tr_tensor_diagonal_codec_option tr_tensor_diagonal_codec_bool)`;;

let tr_tensor_diagonal_recut_starter_packet_codec = new_definition
 `tr_tensor_diagonal_recut_starter_packet_codec s (A:recut_starter) =
    tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_public_codec A)
      (tr_tensor_diagonal_codec_signed (tr_tensor_diagonal_recut_amount_fuel s))`;;

(* Validity and domains of the public and packet codecs. *)

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_OPTION_BOOL_DOM = prove
 (`tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option tr_tensor_diagonal_codec_bool) = (:bool option)`,
  REWRITE_TAC[tr_tensor_diagonal_codec_option; tr_tensor_diagonal_codec_bool; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
              EXTENSION; IN_INSERT; IN_IMAGE; IN_UNIV] THEN
  MESON_TAC[cases "option"]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_CODECS = prove
 (`!s (A:recut_starter).
     tr_tensor_diagonal_recut_starter s A
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_recut_starter_public_codec A) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_public_codec A) =
         tr_tensor_diagonal_recut_starter_public A /\
         tr_tensor_diagonal_codec (tr_tensor_diagonal_recut_starter_packet_codec s A) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_recut_starter_packet_codec s A) =
         tr_tensor_diagonal_recut_starter_packet s A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_starter;
    tr_tensor_diagonal_soup_fast_data] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_recut_starter_public_codec; tr_tensor_diagonal_codec_sum;
    tr_tensor_diagonal_codec_restrict; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS;
      tr_tensor_diagonal_recut_starter_public;
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_OPTION_BOOL_DOM;
      tr_tensor_diagonal_recut_starter_packet_codec;
    TR_TENSOR_DIAGONAL_CODEC_PROD; TR_TENSOR_DIAGONAL_CODEC_SIGNED; tr_tensor_diagonal_codec_prod;
    tr_tensor_diagonal_recut_starter_packet; tr_tensor_diagonal_codec_signed;
      TR_TENSOR_DIAGONAL_CODEC_SUM;
    TR_TENSOR_DIAGONAL_CODEC_OPTION; TR_TENSOR_DIAGONAL_CODEC_BOOL]);;

(* ------------------------------------------------------------------------- *)
(* Executions.                                                               *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_starter_vec = new_definition
 `tr_tensor_diagonal_recut_starter_vec s (A:recut_starter) =
    cartesian_product {i:num | i < tr_tensor_diagonal_recut_block s}
      (\i. NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A)))`;;

let tr_tensor_diagonal_recut_starter_sorted = new_definition
 `tr_tensor_diagonal_recut_starter_sorted (A:recut_starter)
                 (j:K#num#(num->(C+bool option)#int)) <=>
    tr_tensor_diagonal_recut_sparse_sorted
      (tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_recut_starter_public_codec A))
      (tr_tensor_diagonal_recut_capsule_length j) (tr_tensor_diagonal_recut_capsule_packets j)`;;

let tr_tensor_diagonal_recut_starter_ordered = new_definition
 `tr_tensor_diagonal_recut_starter_ordered s (A:recut_starter) (v:num->R option) <=>
    !i j. i < tr_tensor_diagonal_recut_block s /\ j < tr_tensor_diagonal_recut_block s /\ i <= j
          ==> tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A))
                (v i) <=
              tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A))
                (v j)`;;

let tr_tensor_diagonal_recut_starter_pure = new_definition
 `tr_tensor_diagonal_recut_starter_pure s (A:recut_starter) (k:K) (v:num->R option) <=>
    !r. r IN tr_tensor_diagonal_msupp (tr_tensor_diagonal_recut_contents {i:num | i < tr_tensor_diagonal_recut_block s} v)
        ==> tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_starter_soup A) r = k`;;

let tr_tensor_diagonal_recut_starter_pass = new_definition
 `tr_tensor_diagonal_recut_starter_pass s (A:recut_starter)
                 (j:K#num#(num->(C+bool option)#int)) (v:num->R option) <=>
    tr_tensor_diagonal_recut_starter_sorted A j /\ tr_tensor_diagonal_recut_starter_ordered s A v /\
    tr_tensor_diagonal_recut_starter_pure s A (tr_tensor_diagonal_recut_capsule_key j) v /\
    tr_tensor_diagonal_recut_starter_public_sum A
      (tr_tensor_diagonal_recut_contents {i:num | i < tr_tensor_diagonal_recut_block s} v) =
    tr_tensor_diagonal_recut_starter_summary j`;;

let tr_tensor_diagonal_recut_starter_state = new_definition
 `tr_tensor_diagonal_recut_starter_state s (A:recut_starter)
                 (j:K#num#(num->(C+bool option)#int)) =
    {v | v IN tr_tensor_diagonal_recut_starter_vec s A /\ tr_tensor_diagonal_recut_starter_pass s A j v}`;;

let tr_tensor_diagonal_recut_starter_emit = new_definition
 `tr_tensor_diagonal_recut_starter_emit s (j:K#num#(num->(C+bool option)#int)) (v:num->R option) =
    tr_tensor_diagonal_recut_contents {i:num | i < tr_tensor_diagonal_recut_block s} v`;;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_IN_CAPSULE = prove
 (`!(Ks:K->bool) (Ps:P->bool) b k i f.
     (k,i,f) IN tr_tensor_diagonal_recut_capsule Ks Ps b <=>
     k IN Ks /\ i < b /\ f IN cartesian_product {j:num | j < i + 1} (\j. Ps)`,
  REWRITE_TAC[tr_tensor_diagonal_recut_capsule; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STATE = prove
 (`!s (A:recut_starter) j v.
     v IN tr_tensor_diagonal_recut_starter_state s A j
     ==> v IN tr_tensor_diagonal_recut_starter_vec s A /\ tr_tensor_diagonal_recut_starter_sorted A j /\
         tr_tensor_diagonal_recut_starter_ordered s A v /\
         (!r. ~(tr_tensor_diagonal_recut_starter_emit s j v r = 0)
              ==> tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_starter_soup A) r = tr_tensor_diagonal_recut_capsule_key j) /\
         tr_tensor_diagonal_recut_starter_public_sum A (tr_tensor_diagonal_recut_starter_emit s j v) =
         tr_tensor_diagonal_recut_starter_summary j`,
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_state; tr_tensor_diagonal_recut_starter_pass;
              tr_tensor_diagonal_recut_starter_pure; tr_tensor_diagonal_recut_starter_emit;
              tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_LOAD_EMIT = prove
 (`!s (A:recut_starter) j v.
     tr_tensor_diagonal_recut_starter s A /\ j IN tr_tensor_diagonal_recut_starter_job s A /\
     v IN tr_tensor_diagonal_recut_starter_state s A j
     ==> tr_tensor_diagonal_load (tr_tensor_diagonal_recut_starter_public_sum A (tr_tensor_diagonal_recut_starter_emit s j v)) =
         tr_tensor_diagonal_recut_capsule_length j`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STATE; tr_tensor_diagonal_recut_starter_summary;
    TR_TENSOR_DIAGONAL_RECUT_SPARSE_SORTED_LOAD_EQ; tr_tensor_diagonal_recut_starter_sorted]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_SORTED_UNIQUE = prove
 (`!s (A:recut_starter) i j.
     tr_tensor_diagonal_recut_starter s A /\
     i IN tr_tensor_diagonal_recut_starter_job s A /\ j IN tr_tensor_diagonal_recut_starter_job s A /\
     tr_tensor_diagonal_recut_starter_sorted A i /\ tr_tensor_diagonal_recut_starter_sorted A j /\
     tr_tensor_diagonal_recut_capsule_key i = tr_tensor_diagonal_recut_capsule_key j /\
     tr_tensor_diagonal_recut_starter_summary i = tr_tensor_diagonal_recut_starter_summary j
     ==> i = j`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_recut_starter_job; TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_IN_CAPSULE;
     tr_tensor_diagonal_recut_starter_sorted; tr_tensor_diagonal_recut_starter_summary;
     tr_tensor_diagonal_recut_capsule_key; tr_tensor_diagonal_recut_capsule_length; tr_tensor_diagonal_recut_capsule_index;
     tr_tensor_diagonal_recut_capsule_packets; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`s:tr_tensor_diagonal_scale`; `A:recut_starter`;
    `k1:K`; `n1:num`; `f1:num->(C+bool option)#int`; `k2:K`; `n2:num`; `f2:num->(C+bool option)#int`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `ord = tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter))` THEN
  SUBGOAL_THEN `n1:num = n2` SUBST_ALL_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_SPARSE_SORTED_LOAD_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:num` THEN
  ASM_CASES_TAC `t < n2 + 1` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_CARTESIAN_PRODUCT; EXTENSIONAL; IN_ELIM_THM]) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_SPARSE_SORTED_UNIQUE]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_EMIT_NE = prove
 (`!s (A:recut_starter) j v.
     tr_tensor_diagonal_recut_starter s A /\ j IN tr_tensor_diagonal_recut_starter_job s A /\
     v IN tr_tensor_diagonal_recut_starter_state s A j
     ==> ~(tr_tensor_diagonal_recut_starter_emit s j v = tr_tensor_diagonal_mempty)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_LOAD_EMIT;
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_PUBLIC_SUM_EMPTY; TR_TENSOR_DIAGONAL_LOAD_ZERO;
    tr_tensor_diagonal_recut_capsule_length]);;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_REFINE_ORDER = prove
 (`!e:A->num. ?le. tr_tensor_diagonal_linear_order le /\ (!x y. e x < e y ==> le x y)`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_HOST_SIMULATE_REFINE_ORDER);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MONO_LE = prove
 (`!(le:A->A->bool) (e:A->num) D n (v:num->A).
     tr_tensor_diagonal_linear_order le /\ (!x y. e x < e y ==> le x y) /\
     (!x y. x IN D /\ y IN D /\ e x = e y ==> x = y) /\
     (!i. i < n ==> v i IN D) /\
     (!i j. i < n /\ j < n /\ i <= j ==> e (v i) <= e (v j))
     ==> !i j. i < n /\ j < n /\ i <= j ==> le (v i) (v j)`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_HOST_SIMULATE_MONO_LE);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_ROW_CODEC = prove
 (`!s (A:recut_starter).
     tr_tensor_diagonal_recut_starter s A
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A)) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_option (tr_tensor_diagonal_recut_starter_row_codec A)) =
         NONE INSERT IMAGE SOME (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A))`,
  ASM_SMT_TAC[tr_tensor_diagonal_recut_starter; tr_tensor_diagonal_soup_fast_data;
    TR_TENSOR_DIAGONAL_CODEC_OPTION; tr_tensor_diagonal_codec_option;
      TR_TENSOR_DIAGONAL_CODEC_COMPONENTS]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_FAITHFUL = prove
 (`!s (A:recut_starter).
     tr_tensor_diagonal_recut_starter s A
     ==> tr_tensor_diagonal_jobs_faithful (tr_tensor_diagonal_recut_starter_job s A)
           (tr_tensor_diagonal_recut_starter_state s A) tr_tensor_diagonal_recut_capsule_key
           (tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_starter_soup A))
           (tr_tensor_diagonal_recut_starter_emit s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tr_tensor_diagonal_jobs_faithful] THEN
  REPEAT CONJ_TAC THENL
   [MESON_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STATE];
    ASM_MESON_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_EMIT_NE];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_EMIT_NE; tr_tensor_diagonal_mempty; FUN_EQ_THM;
      TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STATE;
      TR_TENSOR_DIAGONAL_RECUT_STARTER_SORTED_UNIQUE];
    MAP_EVERY X_GEN_TAC [`j:K#num#(num->(C+bool option)#int)`; `v:num->R option`; `w:num->R option`] THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_starter_state; tr_tensor_diagonal_recut_starter_pass;
                tr_tensor_diagonal_recut_starter_emit; tr_tensor_diagonal_recut_starter_vec;
                tr_tensor_diagonal_recut_starter_ordered; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_ROW_CODEC) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_CODEC_ENC_NAT)
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)) THEN
    MP_TAC(ISPEC `tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_codec_option
                    (tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter)))`
       TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_REFINE_ORDER) THEN
    DISCH_THEN(X_CHOOSE_THEN `le:R option->R option->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`le:R option->R option->bool`; `tr_tensor_diagonal_recut_block s`; `v:num->R option`; `w:num->R option`]
      TR_TENSOR_DIAGONAL_RECUT_CONTENTS_INJ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MONO_LE THEN
      EXISTS_TAC `tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_codec_option
                    (tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter)))` THEN
      ASM_SMT_TAC[];
      DISCH_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
      ASM_CASES_TAC `i < tr_tensor_diagonal_recut_block s` THEN ASM_SIMP_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[EXTENSIONAL; IN_ELIM_THM]) THEN ASM_SMT_TAC[]]]);;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STARTER_SOUP = prove
 (`!s (A:recut_starter).
     tr_tensor_diagonal_recut_starter s A
     ==> FINITE (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A)) /\
         FINITE (tr_tensor_diagonal_soup_Coord (tr_tensor_diagonal_recut_starter_soup A)) /\
         FINITE (tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A)) /\
         (!r. r IN tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A)
              ==> tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_starter_soup A) r IN
                  tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A)) /\
         FINITE (tr_tensor_diagonal_recut_starter_public A)`,
  REWRITE_TAC[tr_tensor_diagonal_recut_starter; tr_tensor_diagonal_soup] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_starter_public; FINITE_UNION; FINITE_IMAGE;
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_UNIV_EXTRA; FINITE_INSERT; FINITE_EMPTY]);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_PUBLIC_SUPPORT = prove
 (`!s (A:recut_starter) m a.
     tr_tensor_diagonal_recut_starter s A /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A)) m /\
     ~(tr_tensor_diagonal_recut_starter_public_sum A m a = &0)
     ==> a IN tr_tensor_diagonal_recut_starter_public A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_CHARGES_SUPPORT) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  UNDISCH_TAC `~(tr_tensor_diagonal_recut_starter_public_sum (A:recut_starter) m a = &0)` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_SUM_EQ;
    tr_tensor_diagonal_recut_starter_public; IN_UNION; IN_IMAGE; IN_UNIV] THEN
  SPEC_TAC(`a:C+bool option`,`a:C+bool option`) THEN
  MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[tr_tensor_diagonal_sum_elim; injectivity "sum"; distinctness "sum"] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; MESON_TAC[]]);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_SPARSE_CONG = prove
 (`!(ord:C->num) n f g.
     (!i. i < n ==> f i = g i)
     ==> (tr_tensor_diagonal_recut_sparse_sorted ord n f <=> tr_tensor_diagonal_recut_sparse_sorted ord n g) /\
         tr_tensor_diagonal_recut_sparse_summary n f = tr_tensor_diagonal_recut_sparse_summary n g`,
  ASM_SMT_TAC[tr_tensor_diagonal_recut_sparse_sorted; tr_tensor_diagonal_recut_sparse_summary;
    FUN_EQ_THM; ISUM_EQ]);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_LE_REFINE = prove
 (`!(le:A->A->bool) (e:A->num) x y.
     tr_tensor_diagonal_linear_order le /\ (!x y. e x < e y ==> le x y) /\ le x y ==> e x <= e y`,
  MATCH_ACCEPT_TAC TR_TENSOR_DIAGONAL_HOST_SIMULATE_LE_REFINE);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_LOCALIZE = prove
 (`!s (A:recut_starter) x m k.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_recut_starter_soup A) x m /\
     ~(tr_tensor_diagonal_jobs_fiber (tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_starter_soup A)) m k =
       tr_tensor_diagonal_mempty)
     ==> ?j. j IN tr_tensor_diagonal_recut_starter_job s A /\ tr_tensor_diagonal_recut_capsule_key j = k /\
             ?v. v IN tr_tensor_diagonal_recut_starter_state s A j /\
                 tr_tensor_diagonal_recut_starter_emit s j v =
                 tr_tensor_diagonal_jobs_fiber (tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_starter_soup A)) m k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup
                  (A:recut_starter))) m` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_soup_valid]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_mcard (tr_tensor_diagonal_jobs_fiber (tr_tensor_diagonal_soup_key
                  (tr_tensor_diagonal_recut_starter_soup (A:recut_starter))) m k)
                <= tr_tensor_diagonal_recut_block s /\
                (k:K) IN tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(k:K) IN tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup
                    (A:recut_starter))` ASSUME_TAC THENL
     [UNDISCH_TAC `~(tr_tensor_diagonal_jobs_fiber (tr_tensor_diagonal_soup_key
                    (tr_tensor_diagonal_recut_starter_soup (A:recut_starter))) m k =
                    tr_tensor_diagonal_mempty)` THEN
      REWRITE_TAC[tr_tensor_diagonal_jobs_fiber; tr_tensor_diagonal_mfilter; tr_tensor_diagonal_mempty; FUN_EQ_THM;
                  NOT_FORALL_THM] THEN
      DISCH_THEN(X_CHOOSE_THEN `r:R` MP_TAC) THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STARTER_SOUP) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup
                  (A:recut_starter))) m` THEN
      REWRITE_TAC[tr_tensor_diagonal_multiset; tr_tensor_diagonal_msupp; SUBSET; IN_ELIM_THM] THEN ASM_SMT_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `tr_tensor_diagonal_recut_starter s (A:recut_starter)` THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_recut_starter; tr_tensor_diagonal_soup_small_a;
      tr_tensor_diagonal_soup_group; tr_tensor_diagonal_jobs_fiber; tr_tensor_diagonal_recut_block];
    ALL_TAC] THEN
  ABBREV_TAC `g = tr_tensor_diagonal_jobs_fiber (tr_tensor_diagonal_soup_key
                  (tr_tensor_diagonal_recut_starter_soup (A:recut_starter))) m k` THEN
  SUBGOAL_THEN `!r:R. ~(g r = 0) <=> ~(m r = 0) /\
                  tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) r = k`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_jobs_fiber; tr_tensor_diagonal_mfilter]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup
                  (A:recut_starter))) (g:R->num)` ASSUME_TAC THENL
   [SUBGOAL_THEN `tr_tensor_diagonal_msupp (g:R->num) SUBSET tr_tensor_diagonal_msupp m` MP_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_msupp; SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_multiset; FINITE_SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`; `g:R->num`]
    TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a. ~(tr_tensor_diagonal_recut_starter_public_sum (A:recut_starter) g a = &0)
                    ==> a IN tr_tensor_diagonal_recut_starter_public A` ASSUME_TAC THENL
   [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_PUBLIC_SUPPORT]; ALL_TAC] THEN
  ABBREV_TAC `q = tr_tensor_diagonal_recut_starter_public_sum (A:recut_starter) g` THEN
  ABBREV_TAC `n = tr_tensor_diagonal_load (q:C+bool option->int)` THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_STARTER_CODECS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
    THEN
  MP_TAC(MATCH_MP TR_TENSOR_DIAGONAL_CODEC_ENC_NAT (ASSUME
    `tr_tensor_diagonal_codec (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter))`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_recut_starter_public_codec
    (A:recut_starter))`; `q:C+bool option->int`; `n:num`; `tr_tensor_diagonal_recut_amount_fuel s`]
    TR_TENSOR_DIAGONAL_RECUT_SPARSE_EXISTS_SORTED) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[FINITE_SUBSET; TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STARTER_SOUP];
    DISCH_THEN(X_CHOOSE_THEN `f:num->(C+bool option)#int` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `n - 1 + 1 = n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `(k:K, n - 1, RESTRICTION {t:num | t < n} (f:num->(C+bool option)#int))` THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_recut_starter_public_codec (A:recut_starter))`;
                 `n:num`; `RESTRICTION {t:num | t < n} (f:num->(C+bool option)#int)`; `f:num->(C+bool option)#int`]
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_SPARSE_CONG) THEN
  ASM_SIMP_TAC[RESTRICTION; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_recut_starter_job;
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_IN_CAPSULE; tr_tensor_diagonal_recut_capsule_key] THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[RESTRICTION_IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_starter_packet; IN_CROSS_FST_SND; tr_tensor_diagonal_signed; IN_ELIM_THM] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_SPARSE_SORTED_READ;
      tr_tensor_diagonal_recut_sparse_sorted];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_ROW_CODEC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_CODEC_ENC_NAT)
    (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th)) THEN
  MP_TAC(ISPEC `tr_tensor_diagonal_codec_enc_nat (tr_tensor_diagonal_codec_option
                  (tr_tensor_diagonal_recut_starter_row_codec (A:recut_starter)))`
     TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_REFINE_ORDER) THEN
  DISCH_THEN(X_CHOOSE_THEN `le:R option->R option->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`le:R option->R option->bool`; `tr_tensor_diagonal_recut_block s`; `g:R->num`]
    TR_TENSOR_DIAGONAL_RECUT_EXISTS_CONTENTS_EQ) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_multiset];
    DISCH_THEN(X_CHOOSE_THEN `v:num->R option` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `v:num->R option` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_recut_starter_state; IN_ELIM_THM;
    tr_tensor_diagonal_recut_starter_pass; tr_tensor_diagonal_recut_starter_emit;
    tr_tensor_diagonal_recut_starter_pure; tr_tensor_diagonal_recut_starter_sorted;
    tr_tensor_diagonal_recut_starter_summary; tr_tensor_diagonal_recut_capsule_key;
    tr_tensor_diagonal_recut_capsule_length; tr_tensor_diagonal_recut_capsule_index;
    tr_tensor_diagonal_recut_capsule_packets] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_recut_starter_vec; IN_CARTESIAN_PRODUCT; IN_ELIM_THM] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[IN_INSERT; IN_IMAGE] THEN
    MP_TAC(ISPEC `(v:num->R option) i` (cases "option")) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[distinctness "option"; injectivity "option"; UNWIND_THM1] THEN
    MP_TAC(ISPECL [`{i:num | i < tr_tensor_diagonal_recut_block s}`; `v:num->R option`; `a:R`]
      TR_TENSOR_DIAGONAL_RECUT_MEM_CONTENTS) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_multiset];
    ASM_SMT_TAC[tr_tensor_diagonal_recut_starter_ordered;
      TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_LE_REFINE];
    REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN ASM_SMT_TAC[]]);;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MSUPP_NSUM = prove
 (`!(p:J->bool) (h:J->R->num).
     FINITE p
     ==> tr_tensor_diagonal_msupp (\r. nsum p (\j. h j r)) = UNIONS (IMAGE (\j. tr_tensor_diagonal_msupp (h j)) p)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EXTENSION; IN_UNIONS; EXISTS_IN_IMAGE;
    tr_tensor_diagonal_msupp; IN_ELIM_THM; NSUM_EQ_0_IFF] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MISUM_SUPERSET = prove
 (`!(m:R->num) (f:R->int) U.
     tr_tensor_diagonal_msupp m SUBSET U
     ==> tr_tensor_diagonal_misum m f = isum U (\x. &(m x) * f x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_misum] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC ISUM_SUPERSET THEN ASM_SIMP_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM;
    INT_MUL_LZERO]);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MISUM_NSUM = prove
 (`!(p:J->bool) (h:J->R->num) (f:R->int).
     FINITE p /\ (!j. j IN p ==> FINITE (tr_tensor_diagonal_msupp (h j)))
     ==> tr_tensor_diagonal_misum (\r. nsum p (\j. h j r)) f = isum p (\j. tr_tensor_diagonal_misum (h j) f)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `U = UNIONS (IMAGE (\j. tr_tensor_diagonal_msupp ((h:J->R->num) j)) p)` THEN
  SUBGOAL_THEN `FINITE (U:R->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN ASM_SIMP_TAC[FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN p ==> tr_tensor_diagonal_msupp ((h:J->R->num) j) SUBSET U` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\r. nsum p (\j. (h:J->R->num) j r)`; `f:R->int`; `U:R->bool`]
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MISUM_SUPERSET) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MSUPP_NSUM; SUBSET_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS `isum p (\j. isum U (\x. &((h:J->R->num) j x) * (f:R->int) x))` THEN CONJ_TAC THENL
   [ALL_TAC;
    ASM_SMT_TAC[ISUM_EQ; TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MISUM_SUPERSET]] THEN
  MP_TAC(ISPECL [`\j x. &((h:J->R->num) j x) * (f:R->int) x`; `p:J->bool`; `U:R->bool`] ISUM_SWAP) THEN
  ASM_SMT_TAC[ISUM_EQ; REAL_OF_NUM_ISUM; ISUM_RMUL]);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_JOB_FINITE = prove
 (`!s (A:recut_starter).
     tr_tensor_diagonal_recut_starter s A
     ==> FINITE (tr_tensor_diagonal_recut_starter_packet s A) /\ FINITE (tr_tensor_diagonal_recut_starter_job s A)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_CODECS;
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STARTER_SOUP;
    TR_TENSOR_DIAGONAL_CODEC_FINITE_DOM; tr_tensor_diagonal_recut_starter_job;
    TR_TENSOR_DIAGONAL_JOBSL_CAPSULE_FINITE]);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_JOB_KEY = prove
 (`!s (A:recut_starter) j.
     j IN tr_tensor_diagonal_recut_starter_job s A
     ==> tr_tensor_diagonal_recut_capsule_key j IN tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A)`,
  REWRITE_TAC[FORALL_PAIR_THM; tr_tensor_diagonal_recut_starter_job; TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_IN_CAPSULE;
              tr_tensor_diagonal_recut_capsule_key] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_EMIT_MULTISET = prove
 (`!s (A:recut_starter) j v.
     tr_tensor_diagonal_recut_starter s A /\ v IN tr_tensor_diagonal_recut_starter_state s A j
     ==> tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A))
           (tr_tensor_diagonal_recut_starter_emit s j v)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STATE) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STARTER_SOUP) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_msupp (tr_tensor_diagonal_recut_starter_emit s (j:K#num#(num->(C+bool option)#int)) v) SUBSET
                tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup (A:recut_starter))`
    ASSUME_TAC THENL
   [SIMP_TAC[SUBSET; tr_tensor_diagonal_recut_starter_emit; TR_TENSOR_DIAGONAL_RECUT_MEM_CONTENTS;
      FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_recut_starter_vec; IN_CARTESIAN_PRODUCT; IN_IMAGE];
    ASM_REWRITE_TAC[tr_tensor_diagonal_multiset] THEN ASM_MESON_TAC[FINITE_SUBSET]]);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_AGG_MULTISET = prove
 (`!s (A:recut_starter) p v.
     tr_tensor_diagonal_recut_starter s A /\ p SUBSET tr_tensor_diagonal_recut_starter_job s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_starter_state s A) p
     ==> FINITE p /\ (!j. j IN p ==> v j IN tr_tensor_diagonal_recut_starter_state s A j) /\
         tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row (tr_tensor_diagonal_recut_starter_soup A))
           (tr_tensor_diagonal_jobs_aggregate (tr_tensor_diagonal_recut_starter_emit s) p v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (p:K#num#(num->(C+bool option)#int)->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_JOB_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN p ==> (v:K#num#(num->(C+bool option)#int)->num->R option) j IN
                               tr_tensor_diagonal_recut_starter_state s (A:recut_starter) j`
    ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_jobs_choices; IN_CARTESIAN_PRODUCT]; ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_jobs_aggregate; tr_tensor_diagonal_multiset;
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MSUPP_NSUM; UNIONS_SUBSET; FORALL_IN_IMAGE; FINITE_UNIONS;
    FINITE_IMAGE; ETA_AX] THEN
  ASM_MESON_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_EMIT_MULTISET; tr_tensor_diagonal_multiset]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_AGGREGATE = prove
 (`!s (A:recut_starter) p v.
     tr_tensor_diagonal_recut_starter s A /\ p SUBSET tr_tensor_diagonal_recut_starter_job s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_starter_state s A) p
     ==> tr_tensor_diagonal_recut_starter_public_sum A
           (tr_tensor_diagonal_jobs_aggregate (tr_tensor_diagonal_recut_starter_emit s) p v) =
         tr_tensor_diagonal_recut_starter_net p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_public_sum; tr_tensor_diagonal_jobs_total;
    tr_tensor_diagonal_jobs_aggregate;
              tr_tensor_diagonal_recut_starter_net; FUN_EQ_THM] THEN
  X_GEN_TAC `a:C+bool option` THEN
  MP_TAC(ISPECL [`p:K#num#(num->(C+bool option)#int)->bool`;
                 `\j. tr_tensor_diagonal_recut_starter_emit s j ((v:K#num#(num->(C+bool option)#int)->num->R option) j)`;
                 `\r. tr_tensor_diagonal_recut_starter_public_row (A:recut_starter) r a`]
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MISUM_NSUM) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_EMIT_MULTISET; tr_tensor_diagonal_multiset;
    ISUM_EQ;
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STATE; tr_tensor_diagonal_recut_starter_public_sum;
    tr_tensor_diagonal_jobs_total; TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_AGG_MULTISET]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_AGGREGATE_VALID = prove
 (`!s (A:recut_starter) x p v.
     tr_tensor_diagonal_recut_starter s A /\ p SUBSET tr_tensor_diagonal_recut_starter_job s A /\
     tr_tensor_diagonal_jobs_distinct tr_tensor_diagonal_recut_capsule_key p /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_starter_state s A) p
     ==> (tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_recut_starter_soup A) x
            (tr_tensor_diagonal_jobs_aggregate (tr_tensor_diagonal_recut_starter_emit s) p v) <=>
          tr_tensor_diagonal_recut_starter_allowed s A x p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_AGG_MULTISET) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_AGGREGATE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STARTER_SOUP) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  ABBREV_TAC `M = tr_tensor_diagonal_jobs_aggregate (tr_tensor_diagonal_recut_starter_emit s) p
                    (v:K#num#(num->(C+bool option)#int)->num->R option)` THEN
  SUBGOAL_THEN `tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) x M <=>
                tr_tensor_diagonal_recut_starter_admits s A x (tr_tensor_diagonal_recut_starter_net (p:K#num#(num->(C+bool option)#int)->bool))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_VALID_IFF]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) x M
                ==> tr_tensor_diagonal_recut_capsule_volume (p:K#num#(num->(C+bool option)#int)->bool) <= tr_tensor_diagonal_recut_quota s` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`s:tr_tensor_diagonal_scale`; `A:recut_starter`; `x:(num->bool)->bool`; `M:R->num`]
      TR_TENSOR_DIAGONAL_RECUT_STARTER_GROUPED_BOUND) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(ARITH_RULE `a <= b ==> b <= c ==> a <= c`) THEN
    REWRITE_TAC[tr_tensor_diagonal_recut_capsule_volume] THEN
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `nsum (IMAGE tr_tensor_diagonal_recut_capsule_key (p:K#num#(num->(C+bool option)#int)->bool))
                  (\k. tr_tensor_diagonal_load (tr_tensor_diagonal_recut_starter_public_sum (A:recut_starter)
                         (tr_tensor_diagonal_soup_group (tr_tensor_diagonal_recut_starter_soup A) M k)))` THEN
    CONJ_TAC THENL
     [W(MP_TAC o PART_MATCH (lhand o rand) NSUM_IMAGE o rand o snd) THEN
      ANTS_TAC THENL [ASM_SMT_TAC[tr_tensor_diagonal_jobs_distinct]; DISCH_THEN SUBST1_TAC] THEN
      MATCH_MP_TAC EQ_IMP_LE THEN MATCH_MP_TAC NSUM_EQ THEN
      X_GEN_TAC `j:K#num#(num->(C+bool option)#int)` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      MP_TAC(ISPECL [`tr_tensor_diagonal_recut_starter_job s (A:recut_starter)`;
                     `tr_tensor_diagonal_recut_starter_state s (A:recut_starter)`;
                     `tr_tensor_diagonal_recut_capsule_key:K#num#(num->(C+bool option)#int)->K`;
                     `tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_starter_soup (A:recut_starter))`;
                     `tr_tensor_diagonal_recut_starter_emit s:K#num#(num->(C+bool option)#int)->(num->R option)->R->num`;
                     `p:K#num#(num->(C+bool option)#int)->bool`;
                     `v:K#num#(num->(C+bool option)#int)->num->R option`;
                     `j:K#num#(num->(C+bool option)#int)`] TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_READ) THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_FAITHFUL; tr_tensor_diagonal_jobs_fiber;
        tr_tensor_diagonal_soup_group; TR_TENSOR_DIAGONAL_RECUT_STARTER_LOAD_EMIT];
      MATCH_MP_TAC NSUM_SUBSET_SIMPLE THEN ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_JOB_KEY]];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_recut_starter_allowed]);;

(* ------------------------------------------------------------------------- *)
(* Factorization of the starting value.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_starter_factor = new_definition
 `tr_tensor_diagonal_recut_starter_factor s (A:recut_starter) j =
    isum (tr_tensor_diagonal_recut_starter_state s A j)
      (\v. tr_tensor_diagonal_soup_weights (tr_tensor_diagonal_recut_starter_soup A)
             (tr_tensor_diagonal_recut_starter_emit s j v))`;;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_EXPONENT_AGGREGATE = prove
 (`!s (A:recut_starter) p v.
     tr_tensor_diagonal_recut_starter s A /\ p SUBSET tr_tensor_diagonal_recut_starter_job s A /\
     v IN tr_tensor_diagonal_jobs_choices (tr_tensor_diagonal_recut_starter_state s A) p
     ==> tr_tensor_diagonal_soup_exponent (tr_tensor_diagonal_recut_starter_soup A)
           (tr_tensor_diagonal_jobs_aggregate (tr_tensor_diagonal_recut_starter_emit s) p v) =
         tr_tensor_diagonal_recut_starter_temperature p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_AGGREGATE) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_SUM_EQ;
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_AGG_MULTISET] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_sum_elim; tr_tensor_diagonal_recut_extra;
    tr_tensor_diagonal_recut_starter_temperature;
    tr_tensor_diagonal_recut_starter_hot]);;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MIPRODUCT_SUPERSET = prove
 (`!(m:R->num) (w:R->int) U.
     tr_tensor_diagonal_msupp m SUBSET U
     ==> tr_tensor_diagonal_miproduct m w = iproduct U (\x. w x pow m x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_miproduct] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC IPRODUCT_SUPERSET THEN ASM_SIMP_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM;
    INT_POW]);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MIPRODUCT_ADD = prove
 (`!(m1:R->num) m2 (w:R->int).
     FINITE (tr_tensor_diagonal_msupp m1) /\ FINITE (tr_tensor_diagonal_msupp m2)
     ==> tr_tensor_diagonal_miproduct (\x. m1 x + m2 x) w =
         tr_tensor_diagonal_miproduct m1 w * tr_tensor_diagonal_miproduct m2 w`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `U = tr_tensor_diagonal_msupp (m1:R->num) UNION tr_tensor_diagonal_msupp m2` THEN
  SUBGOAL_THEN `FINITE (U:R->bool)` ASSUME_TAC THENL [EXPAND_TAC "U" THEN ASM_REWRITE_TAC[FINITE_UNION]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_msupp (m1:R->num) SUBSET U /\ tr_tensor_diagonal_msupp m2 SUBSET U /\
                tr_tensor_diagonal_msupp (\x. m1 x + m2 x) SUBSET U` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[tr_tensor_diagonal_msupp; SUBSET; IN_UNION; IN_ELIM_THM; ADD_EQ_0] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MIPRODUCT_SUPERSET; IPRODUCT_MUL; INT_POW_ADD]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_WEIGHTS_SUM = prove
 (`!(S:diagonal_soup) (Ix:I->bool) f.
     FINITE Ix /\ (!i. i IN Ix ==> tr_tensor_diagonal_multiset (tr_tensor_diagonal_soup_Row S) (f i))
     ==> tr_tensor_diagonal_soup_weights S (\r. nsum Ix (\i. f i r)) =
         iproduct Ix (\i. tr_tensor_diagonal_soup_weights S (f i))`,
  GEN_TAC THEN REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[NSUM_CLAUSES; IPRODUCT_CLAUSES; tr_tensor_diagonal_soup_weights; tr_tensor_diagonal_miproduct;
                tr_tensor_diagonal_msupp; EMPTY_GSPEC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:I`; `t:I->bool`] THEN STRIP_TAC THEN X_GEN_TAC `f:I->R->num` THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NSUM_CLAUSES; IPRODUCT_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `f:I->R->num`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_weights] THEN
  MP_TAC(ISPECL [`(f:I->R->num) a`; `\r. nsum t (\i. (f:I->R->num) i r)`;
                 `tr_tensor_diagonal_soup_weight (S:diagonal_soup)`]
    TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MIPRODUCT_ADD) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[tr_tensor_diagonal_multiset]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_MSUPP_NSUM; FINITE_UNIONS; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
  ASM_MESON_TAC[tr_tensor_diagonal_multiset]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_VAL_EQ = prove
 (`!s (A:recut_starter) x.
     tr_tensor_diagonal_recut_starter s A
     ==> tr_tensor_diagonal_soup_val s (tr_tensor_diagonal_recut_starter_soup A) x =
         sum {p | tr_tensor_diagonal_recut_starter_allowed s A x p}
             (\p. &2 zpow tr_tensor_diagonal_recut_starter_temperature p *
                  real_of_int (iproduct p (\j. tr_tensor_diagonal_recut_starter_factor s A j)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_JOB_FINITE) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STARTER_SOUP) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  SUBGOAL_THEN `!j. j IN tr_tensor_diagonal_recut_starter_job s (A:recut_starter)
                    ==> FINITE (tr_tensor_diagonal_recut_starter_state s A j)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `tr_tensor_diagonal_recut_starter_vec s (A:recut_starter)` THEN CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_recut_starter_vec] THEN MATCH_MP_TAC FINITE_CARTESIAN_PRODUCT_FINITE THEN
      ASM_SIMP_TAC[FINITE_NUMSEG_LT; FINITE_INSERT; FINITE_IMAGE];
      REWRITE_TAC[tr_tensor_diagonal_recut_starter_state; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_soup_val; tr_tensor_diagonal_soup_config] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_recut_starter_job s (A:recut_starter)`;
                 `tr_tensor_diagonal_recut_starter_state s (A:recut_starter)`;
                 `tr_tensor_diagonal_recut_capsule_key:K#num#(num->(C+bool option)#int)->K`;
                 `tr_tensor_diagonal_soup_key (tr_tensor_diagonal_recut_starter_soup (A:recut_starter))`;
                 `tr_tensor_diagonal_recut_starter_emit s:K#num#(num->(C+bool option)#int)->(num->R option)->R->num`;
                 `tr_tensor_diagonal_soup_term (tr_tensor_diagonal_recut_starter_soup (A:recut_starter))`;
                 `\m. tr_tensor_diagonal_soup_valid s (tr_tensor_diagonal_recut_starter_soup (A:recut_starter)) x m`;
                 `\p. tr_tensor_diagonal_recut_starter_allowed s (A:recut_starter) x p`;
                 `\p:K#num#(num->(C+bool option)#int)->bool. &2 zpow tr_tensor_diagonal_recut_starter_temperature p`;
                 `\(j:K#num#(num->(C+bool option)#int)) (w:num->R option).
                    real_of_int (tr_tensor_diagonal_soup_weights (tr_tensor_diagonal_recut_starter_soup (A:recut_starter))
                                   (tr_tensor_diagonal_recut_starter_emit s j w))`]
    TR_TENSOR_DIAGONAL_JOBS_FAITHFUL_TALLY_PROD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_FAITHFUL];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      SIMP_TAC[tr_tensor_diagonal_recut_starter_allowed];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_LOCALIZE];
      SIMP_TAC[tr_tensor_diagonal_recut_starter_allowed];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_RECUT_STARTER_AGGREGATE_VALID THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN
      STRIP_TAC THEN
      ASM_SIMP_TAC[tr_tensor_diagonal_soup_term;
        TR_TENSOR_DIAGONAL_RECUT_STARTER_EXPONENT_AGGREGATE] THEN AP_TERM_TAC THEN
      REWRITE_TAC[tr_tensor_diagonal_jobs_aggregate] THEN
      MP_TAC(ISPECL [`tr_tensor_diagonal_recut_starter_soup (A:recut_starter)`;
                     `p:K#num#(num->(C+bool option)#int)->bool`;
                     `\j. tr_tensor_diagonal_recut_starter_emit s j ((c:K#num#(num->(C+bool option)#int)->num->R option) j)`]
        TR_TENSOR_DIAGONAL_RECUT_STARTER_WEIGHTS_SUM) THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_EMIT_MULTISET;
        TR_TENSOR_DIAGONAL_GSOCK_REAL_IPRODUCT; TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_AGG_MULTISET]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[IN_ELIM_THM; tr_tensor_diagonal_recut_starter_allowed;
    TR_TENSOR_DIAGONAL_GSOCK_REAL_IPRODUCT; tr_tensor_diagonal_recut_starter_factor; int_isum]);;

(* ------------------------------------------------------------------------- *)
(* Encoding budget and profile entropy.                                      *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_recut_tape = new_definition
 `tr_tensor_diagonal_recut_tape s = tr_tensor_diagonal_scale_B s (10 EXP 230)`;;

let tr_tensor_diagonal_recut_recut_index = new_definition
 `tr_tensor_diagonal_recut_recut_index = tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 2`;;

let tr_tensor_diagonal_recut_volume = new_definition
 `tr_tensor_diagonal_recut_volume s =
    tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s tr_tensor_diagonal_recut_recut_index`;;

let tr_tensor_diagonal_recut_terminals = new_definition
 `tr_tensor_diagonal_recut_terminals s n = (n + 1) * tr_tensor_diagonal_recut_tape s`;;

let TR_TENSOR_DIAGONAL_RECUT_TERMINALS_POS = prove
 (`!s n. 0 < tr_tensor_diagonal_recut_terminals s n`,
  REWRITE_TAC[tr_tensor_diagonal_recut_terminals; tr_tensor_diagonal_recut_tape; tr_tensor_diagonal_scale_B;
              LT_NZ; MULT_EQ_0; EXP_EQ_0; ADD_EQ_0; ARITH_EQ]);;

let tr_tensor_diagonal_recut_Terminals = new_definition
 `tr_tensor_diagonal_recut_Terminals s n = {t:num | t < tr_tensor_diagonal_recut_terminals s n}`;;

let tr_tensor_diagonal_recut_terminal = new_definition
 `tr_tensor_diagonal_recut_terminal s (n:num) (x:num#num) = FST x * tr_tensor_diagonal_recut_tape s + SND x`;;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_BOUND2 = prove
 (`!s. tr_tensor_diagonal_scale s
       ==> tr_tensor_diagonal_recut_quota s * tr_tensor_diagonal_recut_tape s <= tr_tensor_diagonal_recut_volume s`,
  GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_quota; tr_tensor_diagonal_recut_tape; tr_tensor_diagonal_recut_volume;
    tr_tensor_diagonal_recut_recut_index] THEN DISCH_THEN(fun th -> DIAG_BOUND_TAC th [] []));;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_SUM_TERMINALS = prove
 (`!s (A:recut_starter) x p.
     tr_tensor_diagonal_recut_starter s A /\ tr_tensor_diagonal_recut_starter_allowed s A x p
     ==> nsum p (\j. tr_tensor_diagonal_recut_terminals s (tr_tensor_diagonal_recut_capsule_index j)) <=
         tr_tensor_diagonal_recut_volume s`,
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_allowed; tr_tensor_diagonal_recut_starter] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC LE_TRANS `tr_tensor_diagonal_recut_quota s * tr_tensor_diagonal_recut_tape s` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_BOUND2] THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_terminals; NSUM_RMUL; LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
  ASM_REWRITE_TAC[GSYM tr_tensor_diagonal_recut_capsule_length; ETA_AX;
    GSYM tr_tensor_diagonal_recut_capsule_volume]);;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_BOUND3 = prove
 (`!s. tr_tensor_diagonal_scale s
       ==> 3 * (tr_tensor_diagonal_scale_B s (10 EXP 200) + 3 * 1 + 1) + 5 <= tr_tensor_diagonal_scale_B s (10 EXP 210) /\
           tr_tensor_diagonal_scale_B s (10 EXP 210) + (7 * tr_tensor_diagonal_scale_B s (10 EXP 220) + 37) + 1 <=
           tr_tensor_diagonal_scale_B s (10 EXP 225) /\
           tr_tensor_diagonal_scale_B s (10 EXP 200) + tr_tensor_diagonal_scale_B s (10 EXP 225) + 1 <=
           tr_tensor_diagonal_scale_B s (10 EXP 230)`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`) [] []);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_FAST = prove
 (`!s (A:recut_starter).
     tr_tensor_diagonal_recut_starter s A
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_recut_starter_public_codec A)
           (tr_tensor_diagonal_recut_width s) (tr_tensor_diagonal_scale_B s (10 EXP 210))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_starter; tr_tensor_diagonal_soup_fast_data] THEN STRIP_TAC THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `3 * (tr_tensor_diagonal_scale_B s (10 EXP 200) + 3 * 1 + 1) + 5` THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_BOUND3;
    tr_tensor_diagonal_recut_starter_public_codec] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_SUM THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_CODEC_OPTION; TR_TENSOR_DIAGONAL_CODEC_BOOL; TR_TENSOR_DIAGONAL_CODEC_FAST_OPTION;
               TR_TENSOR_DIAGONAL_CODEC_FAST_BOOL; GSYM tr_tensor_diagonal_recut_fuel]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_PACKET_FAST = prove
 (`!s (A:recut_starter).
     tr_tensor_diagonal_recut_starter s A
     ==> tr_tensor_diagonal_codec_fast (tr_tensor_diagonal_recut_starter_packet_codec s A)
           (tr_tensor_diagonal_recut_width s) (tr_tensor_diagonal_scale_B s (10 EXP 225))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_STARTER_CODECS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
    THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_BOUND3) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[tr_tensor_diagonal_recut_starter]; STRIP_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 210) + (7 * tr_tensor_diagonal_scale_B s (10 EXP 220) + 37) + 1` THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_starter_packet_codec; TR_TENSOR_DIAGONAL_CODEC_FAST_PROD;
    TR_TENSOR_DIAGONAL_RECUT_STARTER_PUBLIC_FAST; TR_TENSOR_DIAGONAL_CODEC_SIGNED;
    tr_tensor_diagonal_recut_amount_fuel; TR_TENSOR_DIAGONAL_CODEC_FAST_SIGNED]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_PAIR_FAST = prove
 (`!s (A:recut_starter).
     tr_tensor_diagonal_recut_starter s A
     ==> tr_tensor_diagonal_codec_fast
           (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec A)
              (tr_tensor_diagonal_recut_starter_packet_codec s A))
           (tr_tensor_diagonal_recut_width s) (tr_tensor_diagonal_recut_tape s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_STARTER_CODECS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
    THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_STARTER_PACKET_FAST) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_recut_starter; tr_tensor_diagonal_soup_fast_data] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_recut_starter"
                     with Failure _ -> false)) THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_MONO THEN
  EXISTS_TAC `tr_tensor_diagonal_scale_B s (10 EXP 200) + tr_tensor_diagonal_scale_B s (10 EXP 225) + 1` THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_recut_tape; TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_BOUND3] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_CODEC_FAST_PROD THEN
  ASM_SIMP_TAC[GSYM tr_tensor_diagonal_recut_fuel]);;

let tr_tensor_diagonal_recut_starter_word = new_definition
 `tr_tensor_diagonal_recut_starter_word s (A:recut_starter) (k:K)
                 (p:(C+bool option)#int) =
    tr_tensor_diagonal_codec_patch
      (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec A)
         (tr_tensor_diagonal_recut_starter_packet_codec s A))
      (tr_tensor_diagonal_codec_into_fin
         (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec A)
            (tr_tensor_diagonal_recut_starter_packet_codec s A))
         (tr_tensor_diagonal_recut_tape s))
      (k,p)`;;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_PAIR_CODEC = prove
 (`!s (A:recut_starter).
     tr_tensor_diagonal_recut_starter s A
     ==> tr_tensor_diagonal_codec (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec A)
                                     (tr_tensor_diagonal_recut_starter_packet_codec s A)) /\
         tr_tensor_diagonal_codec_dom (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec A)
                                         (tr_tensor_diagonal_recut_starter_packet_codec s A)) =
         tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A) CROSS tr_tensor_diagonal_recut_starter_packet s A /\
         (!i. i IN tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec A)
                                                   (tr_tensor_diagonal_recut_starter_packet_codec s A))
              ==> tr_tensor_diagonal_codec_into_fin (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec A)
                                                       (tr_tensor_diagonal_recut_starter_packet_codec s A))
                    (tr_tensor_diagonal_recut_tape s) i < tr_tensor_diagonal_recut_tape s) /\
         (!i j. i IN tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec A)
                                                     (tr_tensor_diagonal_recut_starter_packet_codec s A)) /\
                j IN tr_tensor_diagonal_codec_idx (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec A)
                                                     (tr_tensor_diagonal_recut_starter_packet_codec s A)) /\
                tr_tensor_diagonal_codec_into_fin (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec A)
                                                     (tr_tensor_diagonal_recut_starter_packet_codec s A))
                  (tr_tensor_diagonal_recut_tape s) i =
                tr_tensor_diagonal_codec_into_fin (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec A)
                                                     (tr_tensor_diagonal_recut_starter_packet_codec s A))
                  (tr_tensor_diagonal_recut_tape s) j
                ==> i = j)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_CODECS; TR_TENSOR_DIAGONAL_RECUT_STARTER_PAIR_FAST;
    tr_tensor_diagonal_codec_fast;
    tr_tensor_diagonal_recut_starter; tr_tensor_diagonal_soup_fast_data;
      TR_TENSOR_DIAGONAL_CODEC_PROD; tr_tensor_diagonal_codec_prod;
    TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; TR_TENSOR_DIAGONAL_CODEC_INTO_FIN]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_WORD_EASY = prove
 (`!s (A:recut_starter) w (U:X->bool) S r k p i.
     tr_tensor_diagonal_recut_starter s A /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_recut_starter_key_codec A) w U S r k /\
     tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_recut_starter_packet_codec s A) w U S r p /\
     i < tr_tensor_diagonal_recut_tape s
     ==> tr_tensor_diagonal_bit w U S r (\x. tr_tensor_diagonal_recut_starter_word s A (k x) (p x) i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_PAIR_CODEC) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_recut_starter_word] THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter))
                    (tr_tensor_diagonal_recut_starter_packet_codec s A)`;
                 `tr_tensor_diagonal_codec_into_fin
                    (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter))
                       (tr_tensor_diagonal_recut_starter_packet_codec s A)) (tr_tensor_diagonal_recut_tape s)`;
                 `{j:num | j < tr_tensor_diagonal_recut_tape s}`; `w:num`; `U:X->bool`; `S:(X->bool)->bool`; `r:num`;
                 `\x:X. ((k:X->K) x, (p:X->(C+bool option)#int) x)`]
    TR_TENSOR_DIAGONAL_CODEC_EASY_PATCH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter))
                   w (U:X->bool) S r (k:X->K)` THEN
    UNDISCH_TAC `tr_tensor_diagonal_codec_easy (tr_tensor_diagonal_recut_starter_packet_codec s (A:recut_starter))
                   w (U:X->bool) S r (p:X->(C+bool option)#int)` THEN
    SIMP_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_prod;
      TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; FORALL_IN_UNION; FORALL_IN_IMAGE;
      tr_tensor_diagonal_sum_elim];
    REWRITE_TAC[tr_tensor_diagonal_codec_easy; tr_tensor_diagonal_codec_word; TR_TENSOR_DIAGONAL_CODEC_COMPONENTS; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]]);;

let tr_tensor_diagonal_recut_starter_bits = new_definition
 `tr_tensor_diagonal_recut_starter_bits s (A:recut_starter)
                 (j:K#num#(num->(C+bool option)#int)) t =
    tr_tensor_diagonal_recut_starter_word s A (tr_tensor_diagonal_recut_capsule_key j)
      (tr_tensor_diagonal_recut_capsule_packets j (t DIV tr_tensor_diagonal_recut_tape s))
      (t MOD tr_tensor_diagonal_recut_tape s)`;;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_BITS_TERMINAL = prove
 (`!s (A:recut_starter) j i b.
     i < tr_tensor_diagonal_recut_capsule_length j /\ b < tr_tensor_diagonal_recut_tape s
     ==> tr_tensor_diagonal_recut_starter_bits s A j
           (tr_tensor_diagonal_recut_terminal s (tr_tensor_diagonal_recut_capsule_index j) (i,b)) =
         tr_tensor_diagonal_recut_starter_word s A (tr_tensor_diagonal_recut_capsule_key j)
           (tr_tensor_diagonal_recut_capsule_packets j i) b`,
  ASM_SMT_TAC[tr_tensor_diagonal_recut_starter_bits; tr_tensor_diagonal_recut_terminal;
    DIVMOD_UNIQ]);;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_TERMINAL_LT = prove
 (`!s n i b. i < n + 1 /\ b < tr_tensor_diagonal_recut_tape s
             ==> tr_tensor_diagonal_recut_terminal s n (i,b) < tr_tensor_diagonal_recut_terminals s n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_recut_terminal;
    tr_tensor_diagonal_recut_terminals] THEN
  TRANS_TAC LTE_TRANS `(i + 1) * tr_tensor_diagonal_recut_tape s` THEN
  ASM_SMT_TAC[LE_MULT_RCANCEL]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_BITS_INJ = prove
 (`!s (A:recut_starter) n k k' f f'.
     tr_tensor_diagonal_recut_starter s A /\
     k IN tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A) /\
     k' IN tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup A) /\
     (!i. i < n + 1 ==> f i IN tr_tensor_diagonal_recut_starter_packet s A /\
                        f' i IN tr_tensor_diagonal_recut_starter_packet s A) /\
     (!t. t < tr_tensor_diagonal_recut_terminals s n
          ==> tr_tensor_diagonal_recut_starter_bits s A (k,n,f) t = tr_tensor_diagonal_recut_starter_bits s A (k',n,f') t)
     ==> k = k' /\ !i. i < n + 1 ==> f i = f' i`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bits"))))) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_PAIR_CODEC) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < n + 1 ==> (k:K,(f:num->(C+bool option)#int) i) = (k', f' i)` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter))
                      (tr_tensor_diagonal_recut_starter_packet_codec s A)`;
                   `tr_tensor_diagonal_codec_into_fin
                      (tr_tensor_diagonal_codec_prod (tr_tensor_diagonal_recut_starter_key_codec (A:recut_starter))
                         (tr_tensor_diagonal_recut_starter_packet_codec s A)) (tr_tensor_diagonal_recut_tape s)`]
      TR_TENSOR_DIAGONAL_CODEC_PATCH_INJECTIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[IN_CROSS; FUN_EQ_THM] THEN X_GEN_TAC `b:num` THEN
    ASM_CASES_TAC `b < tr_tensor_diagonal_recut_tape s` THENL
     [USE_THEN "bits" (MP_TAC o SPEC `tr_tensor_diagonal_recut_terminal s n (i,b)`) THEN
      ANTS_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_TERMINAL_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_RECUT_STARTER_BITS_TERMINAL;
        tr_tensor_diagonal_recut_capsule_length; tr_tensor_diagonal_recut_capsule_index;
        tr_tensor_diagonal_recut_capsule_key; tr_tensor_diagonal_recut_capsule_packets;
        tr_tensor_diagonal_recut_starter_word];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_CODEC_PATCH_OUTSIDE]];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN
  CONJ_TAC THENL [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN SIMP_TAC[ARITH_RULE `0 < n + 1`]; ASM_SIMP_TAC[]]);;

(* Helper lemmas for the next theorem. *)

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_BOUND4 = prove
 (`!s a c. tr_tensor_diagonal_scale s /\ a <= 2 EXP tr_tensor_diagonal_scale_B s (10 EXP 200) /\
           c <= 2 EXP tr_tensor_diagonal_scale_B s (10 EXP 225)
           ==> (a * (tr_tensor_diagonal_scale_B s (10 EXP 960) * c) + 1) EXP
               (3 * (tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap))) <=
               2 EXP (tr_tensor_diagonal_scale_N s * tr_tensor_diagonal_scale_B s (tr_tensor_diagonal_peak - tr_tensor_diagonal_gap DIV 2))`,
  REPEAT STRIP_TAC THEN DIAG_BOUND_TAC (ASSUME `tr_tensor_diagonal_scale s`)
    [ASSUME `a <= 2 EXP tr_tensor_diagonal_scale_B s (10 EXP 200)`; ASSUME `c <= 2 EXP tr_tensor_diagonal_scale_B s (10 EXP 225)`] []);;

let TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_CODEC_CARD = prove
 (`!c:diagonal_codec.
     tr_tensor_diagonal_codec c ==> CARD (tr_tensor_diagonal_codec_dom c) <= 2 EXP tr_tensor_diagonal_codec_len c`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_CODEC_ENC_NAT) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_codec_enc_nat (c:diagonal_codec)`;
                 `tr_tensor_diagonal_codec_dom (c:diagonal_codec)`] CARD_IMAGE_INJ) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[TR_TENSOR_DIAGONAL_CODEC_FINITE_DOM]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `CARD {n:num | n < 2 EXP tr_tensor_diagonal_codec_len (c:diagonal_codec)}` THEN
  ASM_SIMP_TAC[CARD_SUBSET; FINITE_NUMSEG_LT; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; CARD_NUMSEG_LT;
    LE_REFL]);;

let TR_TENSOR_DIAGONAL_RECUT_STARTER_PROFILE_CARD = prove
 (`!s (A:recut_starter) x.
     tr_tensor_diagonal_recut_starter s A
     ==> FINITE {p | tr_tensor_diagonal_recut_starter_allowed s A x p} /\
         CARD {p | tr_tensor_diagonal_recut_starter_allowed s A x p} <= 2 EXP tr_tensor_diagonal_recut_volume s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_JOB_FINITE) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_STARTER_SOUP) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup (A:recut_starter))`;
                 `tr_tensor_diagonal_recut_starter_packet s (A:recut_starter)`;
                 `tr_tensor_diagonal_recut_packet_limit s`;
                 `\p. tr_tensor_diagonal_recut_starter_allowed s (A:recut_starter) x p`;
                 `tr_tensor_diagonal_recut_quota s`] TR_TENSOR_DIAGONAL_RECUT_CAPSULE_PROFILE_BOUND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_recut_starter_allowed; tr_tensor_diagonal_recut_starter_job];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC LE_TRANS `(CARD (tr_tensor_diagonal_soup_Key (tr_tensor_diagonal_recut_starter_soup
    (A:recut_starter))) * (tr_tensor_diagonal_recut_packet_limit s * CARD
    (tr_tensor_diagonal_recut_starter_packet s A)) + 1) EXP tr_tensor_diagonal_recut_quota s` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_recut_packet_limit; tr_tensor_diagonal_recut_quota;
    tr_tensor_diagonal_recut_volume; tr_tensor_diagonal_recut_recut_index] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_BOUND4 THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_recut_starter; tr_tensor_diagonal_soup_fast_data] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_recut_starter"
                     with Failure _ -> false)) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_RECUT_STARTER_CODECS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC
    THEN
  CONJ_TAC THEN MATCH_MP_TAC LE_TRANS THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_CODEC_CARD; LE_EXP;
      tr_tensor_diagonal_codec_fast; tr_tensor_diagonal_recut_fuel];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_PHASE_B_PROFILE_CODEC_CARD; LE_EXP;
      tr_tensor_diagonal_codec_fast; TR_TENSOR_DIAGONAL_RECUT_STARTER_PACKET_FAST]]);;
