(* ========================================================================= *)
(* Embeddings out of a system extended by new rows or taps, and out of a     *)
(* product of systems, are given by an embedding of the old system (or of    *)
(* the factors pulled back to the product labels) and the new rows or taps   *)
(* in the target (RH_BOSE_ADD_ROWS_EMBEDS_IFF, RH_BOSE_ADD_TAPS_EMBEDS_IFF,  *)
(* RH_BOSE_ADD_TAP_EMBEDS_IFF, RH_BOSE_PROD_EMBEDS_IFF).                     *)
(*                                                                           *)
(* Encoding (RH/rh_pressure_bose_basic.ml).                                  *)
(*  - For new rows the map e is injective on ixsum (rh_bose_x TT) Zs and     *)
(*    maps the new rows into the rows of the target; its restriction to      *)
(*    the old rows is e o ixinl.                                             *)
(*  - A factor pulled back to the product labels is rh_bose_comap TT         *)
(*    (ixprod (rh_bose_l TT) (rh_bose_l UU)) ixfst, and similarly ixsnd.     *)
(*  - The systems are valid (rh_bose r) and new taps are signals.            *)
(*                                                                           *)
(* Overload priority: prioritize_real (stated in the preamble).              *)
(* ========================================================================= *)

type_invention_error := false;;
needs "RH/rh_pressure_bose_basic.ml";;
prioritize_num();;
prioritize_real();;
type_invention_error := true;;

let RH_BOSE_FORALL_IXSUM = prove
 (`!X Y P. (!x. x IN ixsum X Y ==> P x) <=>
           (!x. x IN X ==> P (ixinl x)) /\ (!y. y IN Y ==> P (ixinr y))`,
  REWRITE_TAC[TR_BASIC_IN_IXSUM] THEN MESON_TAC[]);;

let RH_BOSE_RENAME_COMAP = prove
 (`!(r:A ring) (Ls:idx->bool) Ms (g:idx->idx) (f:idx->idx) z.
        (!l. l IN Ms ==> g l IN Ls)
        ==> rh_signal_rename r Ms f (rh_signal_comap Ms g z) =
            rh_signal_comap Ms g (rh_signal_rename r Ls f z)`,
  ASM_SIMP_TAC[rh_signal_rename; rh_signal_comap; RESTRICTION_EXTENSION;
    RESTRICTION]);;

let RH_BOSE_VIEW_LE_CENTER_PROD = prove
 (`!V W C:(real^2)view.
        rh_view_le (rh_view_center (rh_view_prod V W)) (rh_view_center C) <=>
        rh_view_le
          (rh_view_center
             (rh_view_comap (ixprod (rh_view_carrier V) (rh_view_carrier W))
                            V ixfst))
          (rh_view_center C) /\
        rh_view_le
          (rh_view_center
             (rh_view_comap (ixprod (rh_view_carrier V) (rh_view_carrier W))
                            W ixsnd))
          (rh_view_center C)`,
  ASM_SMT_TAC[rh_view_prod; rh_view_le; RH_VIEW_REL_CENTER; RH_VIEW_REL_SUP]);;

let RH_BOSE_ADD_ROWS_EMBEDS_IFF = prove
 (`!(r:A ring) TT UU Zs rw e.
        rh_bose r TT /\
        (!u v. u IN ixsum (rh_bose_x TT) Zs /\ v IN ixsum (rh_bose_x TT) Zs /\
               e u = e v ==> u = v) /\
        (!z. z IN Zs ==> e (ixinr z) IN rh_bose_x UU)
        ==> (rh_bose_embeds r (rh_bose_add_rows r TT Zs rw) UU e <=>
             rh_bose_embeds r TT UU (e o ixinl) /\
             (!z. z IN Zs ==> rh_bose_row UU (e (ixinr z)) = rw z))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[RH_BOSE_EMBEDS_TRANS; RH_BOSE_ADD_ROWS; RH_BOSE_EMBEDS_ADD_ROWS];
      X_GEN_TAC `z:idx` THEN DISCH_TAC THEN
      UNDISCH_TAC `rh_bose_embeds (r:A ring) (rh_bose_add_rows r TT Zs rw) UU e` THEN
      REWRITE_TAC[rh_bose_embeds; rh_bose_add_rows; rh_bose_x; rh_bose_row] THEN
      ASM_SMT_TAC[TR_BASIC_IXINL_IN_IXSUM; RESTRICTION; TR_BASIC_IXCASE]];
    ASM_SMT_TAC[RH_BOSE_EMBEDS_DOT_ADD_ROWS]]);;

let RH_BOSE_ADD_TAPS_EMBEDS_IFF = prove
 (`!(r:A ring) TT UU J b z e.
        rh_bose r TT /\ FINITE J /\
        (!j. j IN J ==> z j IN ring_carrier (rh_bose_signals r TT))
        ==> (rh_bose_embeds r (rh_bose_add_taps TT J b z) UU e <=>
             rh_bose_embeds r TT UU e /\
             (!j. j IN J
                  ==> rh_bose_taps r UU
                        (rh_signal_rename r (rh_bose_l TT) e (z j)) (b j)))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [ASM_SMT_TAC[I_O_ID; RH_BOSE_EMBEDS_TRANS; RH_BOSE_ADD_TAPS;
        RH_BOSE_EMBEDS_ADD_TAPS];
      X_GEN_TAC `j:idx` THEN DISCH_TAC THEN
      UNDISCH_TAC `rh_bose_embeds (r:A ring) (rh_bose_add_taps TT J b z) UU e` THEN
      REWRITE_TAC[rh_bose_embeds; rh_bose_add_taps; rh_bose_i; rh_bose_tap;
                  rh_bose_loc; rh_bose_l; rh_bose_label] THEN
      REWRITE_TAC[GSYM rh_bose_l] THEN
      DISCH_THEN(MP_TAC o SPEC `ixinr j` o CONJUNCT2 o CONJUNCT2 o
                 CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[TR_BASIC_IXINL_IN_IXSUM; RESTRICTION; TR_BASIC_IXCASE]];
    ASM_SMT_TAC[RH_BOSE_EMBEDS_DOT_ADD_TAPS]]);;

let RH_BOSE_ADD_TAP_EMBEDS_IFF = prove
 (`!(r:A ring) TT UU b z e.
        rh_bose r TT /\ z IN ring_carrier (rh_bose_signals r TT)
        ==> (rh_bose_embeds r (rh_bose_add_tap TT b z) UU e <=>
             rh_bose_embeds r TT UU e /\
             rh_bose_taps r UU (rh_signal_rename r (rh_bose_l TT) e z) b)`,
  ASM_SMT_TAC[rh_bose_add_tap; RH_BOSE_ADD_TAPS_EMBEDS_IFF; FINITE_SING]);;

let RH_BOSE_RENAME_COMAP_RENAME = prove
 (`!(r:A ring) (Ls:idx->bool) Ms (Xs:idx->bool) (g:idx->idx) (f:idx->idx)
    (e:idx->idx) z.
        (!l. l IN Ms ==> g l IN Ls) /\
        z IN ring_carrier (rh_signal_ring r Ls Xs)
        ==> rh_signal_rename r Ms e
              (rh_signal_comap Ms g (rh_signal_rename r Ls f z)) =
            rh_signal_rename r Ms (e o f) (rh_signal_comap Ms g z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `Ms:idx->bool`; `g:idx->idx`;
                 `e:idx->idx`;
                 `rh_signal_rename (r:A ring) (Ls:idx->bool) (f:idx->idx)
                    (z:idx->(idx->num)->A)`]
                RH_BOSE_RENAME_COMAP) THEN
  MP_TAC(ISPECL [`r:A ring`; `Ls:idx->bool`; `Ms:idx->bool`; `g:idx->idx`;
                 `(e:idx->idx) o (f:idx->idx)`; `z:idx->(idx->num)->A`]
                RH_BOSE_RENAME_COMAP) THEN
  ASM_SMT_TAC[RH_SIGNAL_RENAME_RENAME]);;

let RH_BOSE_PROD_EMBEDS_IFF = prove
 (`!(r:A ring) TT UU VV e.
        rh_bose r TT /\ rh_bose r UU /\
        (!u v. u IN ixsum (rh_bose_x TT) (rh_bose_x UU) /\
               v IN ixsum (rh_bose_x TT) (rh_bose_x UU) /\ e u = e v ==> u = v)
        ==> (rh_bose_embeds r (rh_bose_prod r TT UU) VV e <=>
             rh_bose_embeds r
               (rh_bose_comap TT (ixprod (rh_bose_l TT) (rh_bose_l UU)) ixfst)
               VV (e o ixinl) /\
             rh_bose_embeds r
               (rh_bose_comap UU (ixprod (rh_bose_l TT) (rh_bose_l UU)) ixsnd)
               VV (e o ixinr))`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[rh_bose_embeds; TR_BASIC_IXPROD_FST_SND; RH_BOSE_COMAP;
    RH_BOSE_PROD] THEN
  REWRITE_TAC[rh_bose_prod; rh_bose_comap; rh_bose_x; rh_bose_row; rh_bose_i;
              rh_bose_loc; rh_bose_tap; rh_bose_label; o_THM] THEN
  REWRITE_TAC[RH_BOSE_FORALL_IXSUM] THEN
  ASM_SMT_TAC[RESTRICTION; TR_BASIC_IXINL_IN_IXSUM; TR_BASIC_IXCASE;
    RH_BOSE_VIEW_LE_CENTER_PROD; rh_bose_l; TR_BASIC_IXSUM_INJ;
      RH_BOSE_RENAME_COMAP_RENAME; rh_bose; rh_bose_signals;
        TR_BASIC_IXPROD_FST_SND]);;
