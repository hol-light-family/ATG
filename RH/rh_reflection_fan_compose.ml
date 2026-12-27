(* ========================================================================= *)
(* Composition of binary splits along the search tree of a fan (the          *)
(* recursive step of A partition into angular sectors, ERH paper): the       *)
(* availability of the binary splits at all walls gives the splitting        *)
(* statement (RH_FAN_SPLITTING_OF_BINARY), with losses and width growth      *)
(* controlled by a logarithmic search depth.                                 *)
(*                                                                           *)
(* Encoding: as in RH/rh_reflection_fan_splitting.ml (K = Q, signals of      *)
(* integers, the phantom coefficient types (:K) (:L) of rh_birth_can) and    *)
(* RH/rh_reflection_fan_wall.ml. The place of a path is written out as the   *)
(* convex hull of U and the walls of the path; the loss and the growth of    *)
(* the width are written out too. The search depth and the lemmas on the     *)
(* places are RH_FAN_COMPOSE_DEPTH, RH_FAN_COMPOSE_PLACE_EMPTY,              *)
(* _PLACE_INSERT, _PLACE_CELL, _PLACE_MONO and RH_FAN_COMPOSE_HOLDS_ON_MONO  *)
(* (also used in RH/erh_reflection_fan_compose.ml, the general version);     *)
(* the recursion is the lemma RH_FAN_COMPOSE_RECURSIVE.                      *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_reflection_fan_splitting.ml";;
needs "RH/rh_reflection_fan_wall.ml";;
needs "RH/rh_reflection_fan_tree.ml";;
needs "RH/rh_primes_digit_width.ml";;
needs "RH/rh_resonance_birth_can.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_FAN_COMPOSE_DEPTH = prove
 (`!n fx fy cut (Q:real).
     rh_fan n fx fy cut /\ &10000 <= Q /\ &n <= Q
     ==> ?d. rh_fan_search n fx fy cut {} d /\
             (&2 pow d - &1) / Q pow 160 <= &1 / Q /\
             &d * (&1001 * lib_rlog Q) <= &10000 * lib_rlog Q pow 2 /\
             Q + &d * (&1001 * lib_rlog Q) <= Q pow 4`,
  REPEAT STRIP_TAC THEN
  MP_TAC(fst(EQ_IMP_RULE(BETA_RULE(ISPEC `\k. n + 2 <= 2 EXP (k + 1)` num_WOP)))) THEN
  ANTS_TAC THENL
   [EXISTS_TAC `n + 1` THEN ASM_SMT_TAC[LT_POW2_REFL];
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)] THEN
  SUBGOAL_THEN `2 EXP k <= n + 2` ASSUME_TAC THENL
   [ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[EXP] THENL [ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k - 1`) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(k = 0) ==> k - 1 < k /\ k - 1 + 1 = k`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `k + 2` THEN
  SUBGOAL_THEN `&1 <= Q /\ &0 < Q` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow (k + 2) <= Q pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW; EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    TRANS_TAC REAL_LE_TRANS `&4 * (Q + &2)` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[];
      REWRITE_TAC[REAL_POW_2] THEN
      MP_TAC(SPECL [`&10000`; `Q:real`; `Q:real`] REAL_LE_RMUL) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[lib_rlog; REAL_LT_IMP_NZ; real_abs; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `&(k + 2) <= &4 * log Q` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2 pow (k + 2)`; `Q pow 2`] LOG_MONO_LE_IMP) THEN
    ASM_SIMP_TAC[REAL_POW_LT; REAL_ARITH `&0 < &2`; LOG_POW] THEN
    MP_TAC LOG_2_BOUNDS THEN
    MP_TAC(SPECL [`&(k + 2)`; `&1 / &2`; `log(&2)`] REAL_LE_LMUL) THEN
    REWRITE_TAC[REAL_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[RH_FAN_SEARCH];
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_POW_LT] THEN
    SUBGOAL_THEN `Q pow 2 <= Q pow 159` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN ASM_SIMP_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&1 / Q * Q pow 160 = Q pow 159` SUBST1_TAC THENL
     [REWRITE_TAC[ARITH_RULE `160 = SUC 159`; real_pow] THEN
      UNDISCH_TAC `&0 < Q` THEN CONV_TAC REAL_FIELD;
      ASM_REAL_ARITH_TAC];
    MP_TAC(SPECL [`&(k + 2)`; `&4 * log Q`; `&1001 * log Q`] REAL_LE_RMUL) THEN
    ASM_SMT_TAC[REAL_LE_MUL];
    MP_TAC(SPECL [`&(k + 2)`; `&4 * log Q`; `&1001 * log Q`] REAL_LE_RMUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `Q:real` LOG_LT_X) THEN ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`log Q`; `Q:real`; `log Q`; `Q:real`] REAL_LE_MUL2) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&4004 * Q * Q <= Q pow 4 - Q` MP_TAC THENL
     [REWRITE_TAC[ARITH_RULE `4 = SUC(SUC(SUC(SUC 0)))`; real_pow; REAL_MUL_RID] THEN
      SUBGOAL_THEN `&10000 * Q <= Q * Q` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&10000 * (Q * Q) <= Q * Q * Q` ASSUME_TAC THENL
       [ASM_SMT_TAC[REAL_LE_RMUL]; ALL_TAC] THEN
      SUBGOAL_THEN `&10000 * (Q * Q * Q) <= Q * Q * Q * Q` ASSUME_TAC THENL
       [ASM_SMT_TAC[REAL_LE_RMUL]; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REAL_ARITH_TAC]);;

let RH_FAN_COMPOSE_PLACE_EMPTY = prove
 (`!(Q:real) U. rh_cell U
        ==> convex hull (U UNION UNIONS (IMAGE (rh_fan_wall Q) {})) = U`,
  ASM_SIMP_TAC[IMAGE_CLAUSES; UNIONS_0; UNION_EMPTY; CONVEX_HULL_EQ; RH_CELL_CONVEX]);;

let RH_FAN_COMPOSE_PLACE_INSERT = prove
 (`!(Q:real) U (pth:real^2->bool) v.
     convex hull (U UNION UNIONS (IMAGE (rh_fan_wall Q) (v INSERT pth))) =
     rh_cell_sup (convex hull (U UNION UNIONS (IMAGE (rh_fan_wall Q) pth)))
                 (rh_fan_wall Q v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[rh_cell_sup; GSYM HULL_UNION_LEFT] THEN
  AP_TERM_TAC THEN REWRITE_TAC[IMAGE_CLAUSES; UNIONS_INSERT] THEN SET_TAC[]);;

let RH_FAN_COMPOSE_PLACE_CELL = prove
 (`!(Q:real) U (pth:real^2->bool).
     rh_cell U /\ FINITE pth
     ==> rh_cell (convex hull (U UNION UNIONS (IMAGE (rh_fan_wall Q) pth)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`pth:real^2->bool`,`pth:real^2->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  ASM_SIMP_TAC[RH_FAN_COMPOSE_PLACE_EMPTY; RH_FAN_COMPOSE_PLACE_INSERT; RH_CELL_SUP;
    RH_FAN_WALL_CELL]);;

let RH_FAN_COMPOSE_PLACE_MONO = prove
 (`!(Q:real) U (A:real^2->bool) B.
     A SUBSET B
     ==> convex hull (U UNION UNIONS (IMAGE (rh_fan_wall Q) A)) SUBSET
         convex hull (U UNION UNIONS (IMAGE (rh_fan_wall Q) B))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HULL_MONO THEN ASM SET_TAC[]);;

let RH_FAN_COMPOSE_HOLDS_ON_MONO = prove
 (`!(V:(real^2)view) A B (x:idx->A).
     rh_view_holds_on V B x /\ A SUBSET B ==> rh_view_holds_on V A x`,
  REWRITE_TAC[rh_view_holds_on; SUBSET] THEN MESON_TAC[]);;

let RH_FAN_COMPOSE_RECURSIVE = prove
 (`!(Q:real) (U:real^2->bool) (kty:K->bool) (lty:L->bool).
   &10000 <= Q /\
   (!v:real^2. ~(v = vec 0)
               ==> rh_fan_binary Q (rh_fan_wall Q v) (rh_fan_wall Q (--v)) kty lty) /\
   rh_cell U
   ==> !n fx fy cut (pth:real^2->bool) d.
         rh_fan_search n fx fy cut pth d
         ==> rh_fan n fx fy cut /\ FINITE pth
             ==> !(S:(real^2)view) (x:idx->int) (h:real).
                   rh_birth_state S /\ &0 <= h /\
                   h + &d * (&1001 * lib_rlog Q) <= Q pow 4 /\
                   (!e. e IN rh_view_carrier S ==> rh_width_le (x e) h) /\
                   rh_view_holds_on (rh_view_center S)
                     (convex hull (U UNION UNIONS (IMAGE (rh_fan_wall Q) pth))) x
                   ==> rh_birth_can S ((&2 pow d - &1) / Q pow 160)
                         (\(Tv:(real^2)view) (g:idx->idx) (y:idx->rh_fan_bin->int).
                            (!e. e IN rh_view_carrier Tv
                                 ==> isum (rh_fan_bins n) (y e) = x (g e)) /\
                            (!i. i IN rh_fan_bins n
                                 ==> rh_view_holds_on (rh_view_center Tv)
                                       (convex hull (U UNION UNIONS
                                          (IMAGE (rh_fan_wall Q)
                                             (rh_fan_sides n fx fy cut i))))
                                       (\e. y e i)) /\
                            (!e i. e IN rh_view_carrier Tv /\ i IN rh_fan_bins n
                                   ==> rh_width_le (y e i)
                                         (h + &d * (&1001 * lib_rlog Q))))
                         kty lty`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "bin")
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `lib_rlog Q = log Q /\ &0 <= log Q /\ log(&2) <= log Q`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[lib_rlog; LOG_POS; LOG_MONO_LE_IMP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RH_FAN_SEARCH_INDUCT THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `fx:real^2`; `fy:real^2`; `cut:num->real`;
                         `pth:real^2->bool`; `d:num`; `i:rh_fan_bin`] THEN
    STRIP_TAC THEN STRIP_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC RH_BIRTH_CAN_PURE THEN
    EXISTS_TAC `\e:idx (j:rh_fan_bin). if j = i then (x:idx->int) e else &0` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_DIV; REAL_POW_LE_1];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[rh_birth_hom] THEN STRIP_TAC THEN
    REWRITE_TAC[o_THM] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ISUM_DELTA];
      X_GEN_TAC `j:rh_fan_bin` THEN DISCH_TAC THEN
      ASM_CASES_TAC `j:rh_fan_bin = i` THEN ASM_REWRITE_TAC[] THENL
       [MATCH_MP_TAC RH_FAN_COMPOSE_HOLDS_ON_MONO THEN
        EXISTS_TAC
         `convex hull (U UNION UNIONS (IMAGE (rh_fan_wall Q) (pth:real^2->bool)))` THEN
        ASM_SIMP_TAC[RH_FAN_COMPOSE_PLACE_MONO; RH_VIEW_HOLDS_ON_PULL; RH_VIEW_REL_CENTER];
        REWRITE_TAC[rh_view_holds_on; RH_VIEW_HOLDS_CONST]];
      ASM_SMT_TAC[RH_WIDTH_LE_ZERO; RH_WIDTH_LE_MONO; REAL_LE_MUL]];
    MAP_EVERY X_GEN_TAC [`n:num`; `fx:real^2`; `fy:real^2`; `cut:num->real`;
                         `pth:real^2->bool`; `d:num`; `v:real^2`] THEN
    REWRITE_TAC[FINITE_INSERT] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    MATCH_MP_TAC(TAUT `(p /\ a /\ b ==> c) ==> (p ==> a) /\ (p ==> b) ==> p ==> c`) THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "ihp") (LABEL_TAC "ihm"))) THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= &d * &1001 * log Q` ASSUME_TAC THENL
     [ASM_SMT_TAC[REAL_LE_MUL];
      ALL_TAC] THEN
    USE_THEN "bin" (MP_TAC o SPECL [`S:(real^2)view`;
      `convex hull (U UNION UNIONS (IMAGE (rh_fan_wall Q) (pth:real^2->bool)))`;
      `x:idx->int`; `h:real`] o REWRITE_RULE[rh_fan_binary] o
      C MATCH_MP (ASSUME `~(v:real^2 = vec 0)`)) THEN
    ASM_SIMP_TAC[RH_FAN_COMPOSE_PLACE_CELL] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_BIND)) THEN
    EXISTS_TAC `(&2 pow d - &1) / Q pow 160 + (&2 pow d - &1) / Q pow 160` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[real_div; REAL_POW_ADD];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`; `yb:idx->int#int`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (LABEL_TAC "ext"))) THEN
    USE_THEN "ext" (MP_TAC o SPECL [`Tv:(real^2)view`; `I:idx->idx`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[RH_BIRTH_HOM_ID]; ALL_TAC] THEN
    ASM_REWRITE_TAC[o_THM; I_THM; GSYM RH_FAN_COMPOSE_PLACE_INSERT] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= h + &1000 * log Q /\
                  (h + &1000 * log Q) + &d * &1001 * log Q <= Q pow 4`
    STRIP_ASSUME_TAC THENL
     [ASM_SMT_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "ihm" (MP_TAC o SPECL
     [`Tv:(real^2)view`; `\e. SND((yb:idx->int#int) e)`; `h + &1000 * log Q`]) THEN
    REMOVE_THEN "ihp" (MP_TAC o SPECL
     [`Tv:(real^2)view`; `\e. FST((yb:idx->int#int) e)`; `h + &1000 * log Q`]) THEN
    ASM_REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
      RH_BIRTH_CAN_MAP) o MATCH_MP RH_BIRTH_CAN_PROD) THEN
    EXISTS_TAC `\(t:idx) (z:(rh_fan_bin->int)#(rh_fan_bin->int)) (i:rh_fan_bin).
                   FST z i + SND z i` THEN
    MAP_EVERY X_GEN_TAC [`W:(real^2)view`; `f':idx->idx`;
                         `z:idx->(rh_fan_bin->int)#(rh_fan_bin->int)`] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "ext" (MP_TAC o SPECL [`W:(real^2)view`; `f':idx->idx`]) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[ISUM_ADD; RH_FAN_BIN_CARD];
      ASM_SMT_TAC[rh_view_holds_on; RH_VIEW_HOLDS_COMBINE];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC RH_WIDTH_LE_MONO THEN
      EXISTS_TAC `((h + &1000 * log Q) + &d * &1001 * log Q) + log(&2)` THEN
      ASM_SMT_TAC[RH_WIDTH_LE_ADD_SAME]]]);;

let RH_FAN_SPLITTING_OF_BINARY = prove
 (`!(Q:real) (kty:K->bool) (lty:L->bool).
        &10000 <= Q /\
        (!v:real^2. ~(v = vec 0)
                    ==> rh_fan_binary Q (rh_fan_wall Q v) (rh_fan_wall Q (--v))
                                      kty lty)
        ==> rh_fan_splitting Q kty lty`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bin")) THEN
  REWRITE_TAC[rh_fan_splitting] THEN
  SUBGOAL_THEN `rh_cell {vec 0:real^2}` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM rh_cell_zero; RH_CELL_ZERO]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    EXISTS_TAC `\i. convex hull ({vec 0:real^2} UNION
                     UNIONS (IMAGE (rh_fan_wall Q) (rh_fan_sides n fx fy cut i)))` THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RH_FAN_COMPOSE_PLACE_CELL; RH_FAN_CARD_SIDES];
      REPEAT GEN_TAC THEN
      REWRITE_TAC[RH_FAN_MEM_INSIDE_IFF; NOT_FORALL_THM; NOT_IMP; REAL_NOT_LT] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `v:real^2` STRIP_ASSUME_TAC)) THEN
      TRANS_TAC REAL_LE_TRANS `rh_pl_fun (rh_cell_support (rh_fan_wall Q v)) P` THEN CONJ_TAC THENL
       [ASM_SMT_TAC[RH_FAN_WALL_SUPPORT; RH_FAN_SIDE_NE_ZERO];
        MATCH_MP_TAC(REWRITE_RULE[rh_pl_le; RIGHT_IMP_FORALL_THM]
          RH_CELL_SUPPORT_MONO) THEN
        ASM_SIMP_TAC[RH_FAN_WALL_CELL; RH_FAN_COMPOSE_PLACE_CELL;
                     RH_FAN_CARD_SIDES] THEN
        TRANS_TAC SUBSET_TRANS `{vec 0:real^2} UNION UNIONS (IMAGE (rh_fan_wall Q) (rh_fan_sides n
          fx fy cut i))` THEN
        REWRITE_TAC[HULL_SUBSET] THEN ASM SET_TAC[]];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    MP_TAC(SPEC_ALL RH_FAN_COMPOSE_DEPTH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC_ALL RH_FAN_COMPOSE_RECURSIVE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    ASM_REWRITE_TAC[FINITE_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPECL [`S:(real^2)view`; `x:idx->int`; `h:real`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RH_FAN_COMPOSE_PLACE_EMPTY] THEN ASM_REAL_ARITH_TAC;
      DISCH_TAC] THEN
    MATCH_MP_TAC RH_BIRTH_CAN_MONO THEN
    EXISTS_TAC `(&2 pow d - &1) / Q pow 160` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_WEAKEN)) THEN
    MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`; `y:idx->rh_fan_bin->int`] THEN
    REWRITE_TAC[rh_cell_sup; GSYM HULL_UNION_RIGHT] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_CELL_ZERO_MEM;
                   SET_RULE `(a:real^2) IN s ==> s UNION {a} UNION t = s UNION t`];
      ASM_SMT_TAC[RH_WIDTH_LE_MONO]];
    X_CHOOSE_THEN `v:real^2` STRIP_ASSUME_TAC (SPEC `Q:real` RH_FAN_GAP_TIPS) THEN
    REWRITE_TAC[rh_fan_binary] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    REMOVE_THEN "bin" (MP_TAC o SPECL [`S:(real^2)view`; `U:real^2->bool`;
      `x:idx->int`; `h:real`] o REWRITE_RULE[rh_fan_binary] o
      C MATCH_MP (ASSUME `~(v:real^2 = vec 0)`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_WEAKEN)) THEN
    ASM_SMT_TAC[RH_FAN_COMPOSE_HOLDS_ON_MONO; rh_cell_sup; HULL_MONO]]);;
