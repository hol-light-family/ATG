(* ========================================================================= *)
(* Composition of binary splits along the search tree of a fan (the          *)
(* recursive step of A partition into angular sectors, ERH paper) for a      *)
(* general number field K: the availability of the binary splits at all      *)
(* walls gives the splitting statement, with losses and width growth         *)
(* controlled by a logarithmic search depth. General version of              *)
(* RH/rh_reflection_fan_compose.ml (K = Q there).                            *)
(*                                                                           *)
(*   ERH_FAN_SPLITTING_OF_BINARY      binary splits at all walls give the    *)
(*                                    splitting statement                    *)
(*                                                                           *)
(* Encoding: as in RH/erh_reflection_fan_splitting.ml (k:A ring, signals     *)
(* with values in ring_of_integers k, widths                                 *)
(* erh_width_le (ring_of_integers k), the phantom coefficient types (:K)     *)
(* (:L) of rh_birth_can) and RH/rh_reflection_fan_wall.ml. That K is a       *)
(* number field is the hypothesis number_field k. The place of a path is     *)
(* written out as the convex hull of U and the walls of the path; the loss   *)
(* and the growth of the width are written out too. The search depth and     *)
(* the lemmas on the places are RH_FAN_COMPOSE_DEPTH,                        *)
(* RH_FAN_COMPOSE_PLACE_EMPTY, _PLACE_INSERT, _PLACE_CELL, _PLACE_MONO and   *)
(* RH_FAN_COMPOSE_HOLDS_ON_MONO of RH/rh_reflection_fan_compose.ml (they do  *)
(* not depend on K); the recursion is the internal lemma                     *)
(* ERH_FAN_COMPOSE_RECURSIVE (signals with values in ring_of_integers k).    *)
(* Arithmetic priority: real.                                                *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/erh_reflection_fan_splitting.ml";;
needs "RH/rh_reflection_fan_wall.ml";;
needs "RH/rh_reflection_fan_tree.ml";;
needs "RH/erh_primes_digit_width.ml";;
needs "RH/rh_resonance_birth_can.ml";;
needs "RH/rh_reflection_fan_compose.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Internal: the recursion along the search tree.                            *)
(* ------------------------------------------------------------------------- *)

let ERH_FAN_COMPOSE_RECURSIVE = prove
 (`!(k:A ring) (Q:real) (U:real^2->bool) (kty:K->bool) (lty:L->bool).
   &10000 <= Q /\
   (!v:real^2. ~(v = vec 0)
               ==> erh_fan_binary k Q (rh_fan_wall Q v) (rh_fan_wall Q (--v)) kty lty) /\
   rh_cell U
   ==> !n fx fy cut (pth:real^2->bool) d.
         rh_fan_search n fx fy cut pth d
         ==> rh_fan n fx fy cut /\ FINITE pth
             ==> !(S:(real^2)view) (x:idx->A) (h:real).
                   rh_birth_state S /\ &0 <= h /\
                   h + &d * (&1001 * lib_rlog Q) <= Q pow 4 /\
                   (!e. e IN rh_view_carrier S
                        ==> erh_width_le (ring_of_integers k) (x e) h) /\
                   rh_view_holds_on (rh_view_center S)
                     (convex hull (U UNION UNIONS (IMAGE (rh_fan_wall Q) pth))) x
                   ==> rh_birth_can S ((&2 pow d - &1) / Q pow 160)
                         (\(Tv:(real^2)view) (g:idx->idx) (y:idx->rh_fan_bin->A).
                            (!e. e IN rh_view_carrier Tv
                                 ==> ring_sum (ring_of_integers k) (rh_fan_bins n)
                                       (y e) = x (g e)) /\
                            (!i. i IN rh_fan_bins n
                                 ==> rh_view_holds_on (rh_view_center Tv)
                                       (convex hull (U UNION UNIONS
                                          (IMAGE (rh_fan_wall Q)
                                             (rh_fan_sides n fx fy cut i))))
                                       (\e. y e i)) /\
                            (!e i. e IN rh_view_carrier Tv /\ i IN rh_fan_bins n
                                   ==> erh_width_le (ring_of_integers k) (y e i)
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
    EXISTS_TAC `\e:idx (j:rh_fan_bin). if j = i then (x:idx->A) e
                                       else ring_0 (ring_of_integers (k:A ring))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SMT_TAC[REAL_LE_DIV; REAL_POW_LE_1];
      ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    REWRITE_TAC[rh_birth_hom] THEN STRIP_TAC THEN
    REWRITE_TAC[o_THM; RING_SUM_DELTA] THEN REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[erh_width_le];
      X_GEN_TAC `j:rh_fan_bin` THEN DISCH_TAC THEN
      ASM_CASES_TAC `j:rh_fan_bin = i` THEN ASM_REWRITE_TAC[] THENL
       [MATCH_MP_TAC RH_FAN_COMPOSE_HOLDS_ON_MONO THEN
        EXISTS_TAC
         `convex hull (U UNION UNIONS (IMAGE (rh_fan_wall Q) (pth:real^2->bool)))` THEN
        ASM_SIMP_TAC[RH_FAN_COMPOSE_PLACE_MONO; RH_VIEW_HOLDS_ON_PULL; RH_VIEW_REL_CENTER];
        REWRITE_TAC[rh_view_holds_on; RH_VIEW_HOLDS_CONST]];
      ASM_SMT_TAC[ERH_WIDTH_LE_ZERO; ERH_WIDTH_LE_MONO; REAL_LE_MUL]];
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
      `x:idx->A`; `h:real`] o REWRITE_RULE[erh_fan_binary] o
      C MATCH_MP (ASSUME `~(v:real^2 = vec 0)`)) THEN
    ASM_SIMP_TAC[RH_FAN_COMPOSE_PLACE_CELL] THEN
    ANTS_TAC THENL [ASM_SMT_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_BIND)) THEN
    EXISTS_TAC `(&2 pow d - &1) / Q pow 160 + (&2 pow d - &1) / Q pow 160` THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[real_div; REAL_POW_ADD];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`; `yb:idx->A#A`] THEN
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
     [`Tv:(real^2)view`; `\e. SND((yb:idx->A#A) e)`; `h + &1000 * log Q`]) THEN
    REMOVE_THEN "ihp" (MP_TAC o SPECL
     [`Tv:(real^2)view`; `\e. FST((yb:idx->A#A) e)`; `h + &1000 * log Q`]) THEN
    ASM_REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP (ONCE_REWRITE_RULE[IMP_CONJ]
      RH_BIRTH_CAN_MAP) o MATCH_MP RH_BIRTH_CAN_PROD) THEN
    EXISTS_TAC `\(t:idx) (z:(rh_fan_bin->A)#(rh_fan_bin->A)) (i:rh_fan_bin).
                   ring_add (ring_of_integers (k:A ring)) (FST z i) (SND z i)` THEN
    MAP_EVERY X_GEN_TAC [`W:(real^2)view`; `f':idx->idx`;
                         `z:idx->(rh_fan_bin->A)#(rh_fan_bin->A)`] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    REMOVE_THEN "ext" (MP_TAC o SPECL [`W:(real^2)view`; `f':idx->idx`]) THEN
    ASM_REWRITE_TAC[o_THM] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    REPEAT CONJ_TAC THENL
     [ASM_SMT_TAC[RING_SUM_ADD; RH_FAN_BIN_CARD; erh_width_le];
      ASM_SMT_TAC[rh_view_holds_on; RH_VIEW_HOLDS_COMBINE];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      MATCH_MP_TAC ERH_WIDTH_LE_MONO THEN
      EXISTS_TAC `((h + &1000 * log Q) + &d * &1001 * log Q) + log(&2)` THEN
      ASM_SMT_TAC[ERH_WIDTH_LE_ADD_SAME]]]);;

(* ------------------------------------------------------------------------- *)
(* Composition: binary splits at all walls give the splitting statement.     *)
(* ------------------------------------------------------------------------- *)

let ERH_FAN_SPLITTING_OF_BINARY = prove
 (`!(k:A ring) (Q:real) (kty:K->bool) (lty:L->bool).
        number_field k /\ &10000 <= Q /\
        (!v:real^2. ~(v = vec 0)
                    ==> erh_fan_binary k Q (rh_fan_wall Q v)
                                       (rh_fan_wall Q (--v)) kty lty)
        ==> erh_fan_splitting k Q kty lty`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "bin"))) THEN
  REWRITE_TAC[erh_fan_splitting] THEN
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
    MP_TAC(SPEC_ALL ERH_FAN_COMPOSE_RECURSIVE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> FIRST_ASSUM(MP_TAC o MATCH_MP th)) THEN
    ASM_REWRITE_TAC[FINITE_EMPTY] THEN
    DISCH_THEN(MP_TAC o SPECL [`S:(real^2)view`; `x:idx->A`; `h:real`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[RH_FAN_COMPOSE_PLACE_EMPTY] THEN ASM_REAL_ARITH_TAC;
      DISCH_TAC] THEN
    MATCH_MP_TAC RH_BIRTH_CAN_MONO THEN
    EXISTS_TAC `(&2 pow d - &1) / Q pow 160` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_WEAKEN)) THEN
    MAP_EVERY X_GEN_TAC [`Tv:(real^2)view`; `f:idx->idx`; `y:idx->rh_fan_bin->A`] THEN
    REWRITE_TAC[rh_cell_sup; GSYM HULL_UNION_RIGHT] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[RH_CELL_ZERO_MEM;
                   SET_RULE `(a:real^2) IN s ==> s UNION {a} UNION t = s UNION t`];
      ASM_SMT_TAC[ERH_WIDTH_LE_MONO]];
    X_CHOOSE_THEN `v:real^2` STRIP_ASSUME_TAC (SPEC `Q:real` RH_FAN_GAP_TIPS) THEN
    REWRITE_TAC[erh_fan_binary] THEN
    REPEAT GEN_TAC THEN
    STRIP_TAC THEN
    REMOVE_THEN "bin" (MP_TAC o SPECL [`S:(real^2)view`; `U:real^2->bool`;
      `x:idx->A`; `h:real`] o REWRITE_RULE[erh_fan_binary] o
      C MATCH_MP (ASSUME `~(v:real^2 = vec 0)`)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o MATCH_MP
      (ONCE_REWRITE_RULE[IMP_CONJ] RH_BIRTH_CAN_WEAKEN)) THEN
    ASM_SMT_TAC[RH_FAN_COMPOSE_HOLDS_ON_MONO; rh_cell_sup; HULL_MONO]]);;
