(* ------------------------------------------------------------------------- *)
(* Interfaces for the disk theorems: the existence of open lifts (ordering   *)
(* exposed stubs for substitution), the sparsity of limited maps (sparse     *)
(* minors from low rank) with its consequence for panels, and panel          *)
(* certificates (locally certifiable panels). The existence of panel         *)
(* certificates is no proposition of its own: it is the statement of the     *)
(* theorem TR_TENSOR_DIAGONAL_HAS_PANEL_CERT_ASSEMBLY_STEP in                *)
(* Tensor/tr_tensor_diagonal_disk_panel.ml.                                  *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_disk.ml and            *)
(* Tensor/tr_tensor_diagonal_separator_spec.ml):                             *)
(* - The existence of open lifts and the sparsity of limited maps are        *)
(*   stated for finite vertex sets of numbers, with the map validity         *)
(*   tr_tensor_diagonal_map V G. Their forms for vertex sets of any type     *)
(*   are the theorems ending in _ANY.                                        *)
(* - The existence of open lifts is no proposition of its own: it is the     *)
(*   statement of TR_TENSOR_DIAGONAL_HAS_OPEN_LIFT_ASSEMBLY_STEP in          *)
(*   Tensor/tr_tensor_diagonal_disk_routing.ml. There the predicate S and    *)
(*   the range condition are taken on the darts of V; stub is a function on  *)
(*   the numbers below k with values darts of V, injective there, and the    *)
(*   list of its values is list_of_seq stub k. The form for vertex sets of   *)
(*   any type, TR_TENSOR_DIAGONAL_HAS_OPEN_LIFT_ANY, which cites that        *)
(*   theorem, is proved in Tensor/tr_tensor_diagonal_grammar_replace.ml, in  *)
(*   front of its use. This file keeps the transport lemmas of that proof.   *)
(* - The sparsity of limited maps is no proposition of its own either: it    *)
(*   is the statement of TR_TENSOR_DIAGONAL_SPARSE_GENUS_ASSEMBLY_STEP in    *)
(*   Tensor/tr_tensor_diagonal_disk_routing.ml; its form for vertex sets of  *)
(*   any type, TR_TENSOR_DIAGONAL_SPARSE_GENUS_ANY, and the consequence for  *)
(*   panels, TR_TENSOR_DIAGONAL_MAP_PANEL_SPARSE, are proved there, behind   *)
(*   it. This file keeps the transport lemmas of that proof.                 *)
(* - A panel certificate is a define_type record (alphabet, test, name)      *)
(*   polymorphic in the alphabet type, with validity                         *)
(*   tr_tensor_diagonal_panel_cert M b P. Environments are those of          *)
(*   Tensor/tr_tensor_diagonal_map.ml, with labels (terminal, code) of type  *)
(*   num option # A. The conditions valid, sound and rooted quantify over    *)
(*   finite vertex sets of numbers (for vertex sets of any type:             *)
(*   TR_TENSOR_DIAGONAL_PANEL_CERT_VALID_ANY, _SOUND_ANY, _ROOTED_ANY);      *)
(*   terminal is a function with the typing hypothesis that its values       *)
(*   SOME i satisfy i < b (part of tr_tensor_diagonal_map_panel in valid);   *)
(*   the unique existence of a labelling is                                  *)
(*   tr_tensor_diagonal_unique_labelling                                     *)
(*   (Tensor/tr_tensor_diagonal_separator_spec.ml).                          *)
(* - TR_TENSOR_DIAGONAL_HAS_PANEL_CERT_ASSEMBLY_STEP has the hypothesis      *)
(*   ~(b = 0) and asks for certificates with alphabet of num;                *)
(*   TR_TENSOR_DIAGONAL_PANEL_CERT_TO_NUM transports a certificate over any  *)
(*   alphabet type to num.                                                   *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 27 of the 28 theorems of this file are kept.  *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_disk_basic.ml";;
needs "Tensor/tr_tensor_diagonal_separator_spec.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Open lifts: lemmas for TR_TENSOR_DIAGONAL_HAS_OPEN_LIFT_ANY, the          *)
(* existence of open lifts for vertex sets of any type.                      *)
(* ------------------------------------------------------------------------- *)

(* Transport along bijections of vertex sets: congruences and renamings      *)
(* (auxiliary lemmas).                                                       *)

let TR_TENSOR_DIAGONAL_DSPEC_FINITE_EQUIV = prove
 (`!V:A->bool. FINITE V ==> ?e e'. tr_tensor_diagonal_equiv V {i:num | i < CARD V} e e'`,
  ASM_SIMP_TAC[tr_tensor_diagonal_equiv; CARD_EQ_BIJECTIONS; FINITE_NUMSEG_LT; CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_DSPEC_EQUIV_SYM = prove
 (`!(V:A->bool) (W:B->bool) e e'. tr_tensor_diagonal_equiv V W e e' ==> tr_tensor_diagonal_equiv W V e' e`,
  REWRITE_TAC[tr_tensor_diagonal_equiv] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_DSPEC_RENAME_RENAME = prove
 (`!(V:A->bool) (W:B->bool) G e e' d.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\ d IN tr_tensor_diagonal_dart V
     ==> tr_tensor_diagonal_map_rename (tr_tensor_diagonal_map_rename G e e') e' e d = G d`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_rename; tr_tensor_diagonal_on_dart;
              tr_tensor_diagonal_equiv; TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map]);;

let TR_TENSOR_DIAGONAL_DSPEC_FLOW_GCONG = prove
 (`!(V:A->bool) G G' b (u:A#num->real^N).
     (!d. d IN tr_tensor_diagonal_dart V ==> G d = G' d)
     ==> (tr_tensor_diagonal_map_flow V G b u <=> tr_tensor_diagonal_map_flow V G' b u)`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_flow]);;

let TR_TENSOR_DIAGONAL_DSPEC_DISK_GCONG = prove
 (`!(V:A->bool) G G' b.
     (!d. d IN tr_tensor_diagonal_dart V ==> G d = G' d)
     ==> (tr_tensor_diagonal_map_disk V G b <=> tr_tensor_diagonal_map_disk V G' b)`,
  SMT_TAC[tr_tensor_diagonal_map_disk; TR_TENSOR_DIAGONAL_DSPEC_FLOW_GCONG]);;

let TR_TENSOR_DIAGONAL_DSPEC_OPEN_LIFT_GCONG = prove
 (`!(V:A->bool) G G' b.
     (!d. d IN tr_tensor_diagonal_dart V ==> G d = G' d)
     ==> (tr_tensor_diagonal_map_open_lift V G b <=> tr_tensor_diagonal_map_open_lift V G' b)`,
  SMT_TAC[tr_tensor_diagonal_map_open_lift; TR_TENSOR_DIAGONAL_DSPEC_FLOW_GCONG]);;

let TR_TENSOR_DIAGONAL_DSPEC_MAP_GCONG = prove
 (`!(V:A->bool) G G'.
     (!d. d IN tr_tensor_diagonal_dart V ==> G d = G' d)
     ==> (tr_tensor_diagonal_map V G <=> tr_tensor_diagonal_map V G')`,
  REWRITE_TAC[tr_tensor_diagonal_map] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_DSPEC_PRECONN_GCONG = prove
 (`!(V:A->bool) G G'.
     tr_tensor_diagonal_map V G /\ (!d. d IN tr_tensor_diagonal_dart V ==> G d = G' d) /\
     tr_tensor_diagonal_map_preconn V G
     ==> tr_tensor_diagonal_map_preconn V G'`,
  REWRITE_TAC[tr_tensor_diagonal_map_preconn] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:A#num->A#num`; `x:A`; `y:A`;
                 `\v:A. v IN V /\ tr_tensor_diagonal_map_reach (G':A#num->A#num) x v`]
                TR_TENSOR_DIAGONAL_MAP_REACH_INDUCT) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_REACH_REFL; TR_TENSOR_DIAGONAL_MAP_IN_DART;
    TR_TENSOR_DIAGONAL_MAP_FLIP_IN; TR_TENSOR_DIAGONAL_MAP_REACH_TRANS;
    TR_TENSOR_DIAGONAL_MAP_REACH_FLIP]);;

let TR_TENSOR_DIAGONAL_DSPEC_PANEL_CONG = prove
 (`!b (V:A->bool) G G' t t'.
     (!d. d IN tr_tensor_diagonal_dart V ==> G d = G' d) /\ (!v. v IN V ==> t v = t' v)
     ==> (tr_tensor_diagonal_map_panel b V G t <=> tr_tensor_diagonal_map_panel b V G' t')`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_map_panel] THEN
  MATCH_MP_TAC(TAUT `(a <=> a') /\ (a ==> ((b <=> b') /\ (c <=> c') /\ (d <=> d') /\ (e <=> e') /\ (f <=> f')))
                     ==> (a /\ b /\ c /\ d /\ e /\ f <=> a' /\ b' /\ c' /\ d' /\ e' /\ f')`) THEN
  CONJ_TAC THENL [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSPEC_MAP_GCONG]; DISCH_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSPEC_PRECONN_GCONG; TR_TENSOR_DIAGONAL_DSPEC_MAP_GCONG];
    ASM_MESON_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSPEC_DISK_GCONG]]);;

(* ------------------------------------------------------------------------- *)
(* Sparse genus: lemmas for TR_TENSOR_DIAGONAL_SPARSE_GENUS_ANY, the         *)
(* sparsity of limited maps for vertex sets of any type.                     *)
(* ------------------------------------------------------------------------- *)

(* Transport of limited genus and of sparsity (auxiliary lemmas).            *)

let TR_TENSOR_DIAGONAL_DSPEC_DART_IMAGE = prove
 (`!(V:A->bool) (W:B->bool) e e'.
     tr_tensor_diagonal_equiv V W e e'
     ==> tr_tensor_diagonal_dart W = IMAGE (tr_tensor_diagonal_on_dart e) (tr_tensor_diagonal_dart V) /\
         (!d d'. d IN tr_tensor_diagonal_dart V /\ d' IN tr_tensor_diagonal_dart V /\
                 tr_tensor_diagonal_on_dart e d = tr_tensor_diagonal_on_dart e d' ==> d = d')`,
  REWRITE_TAC[tr_tensor_diagonal_equiv; EXTENSION; IN_IMAGE; FORALL_PAIR_THM; EXISTS_PAIR_THM;
              TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_on_dart; PAIR_EQ] THEN
  MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_DSPEC_LIMITED_RENAME = prove
 (`!(V:A->bool) (W:B->bool) G e e' k.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\ tr_tensor_diagonal_map_limited V G k
     ==> tr_tensor_diagonal_map_limited W (tr_tensor_diagonal_map_rename G e e') k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_limited] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c:num->A#num->real` (LABEL_TAC "lim")))) THEN
  EXISTS_TAC `\i d. (c:num->A#num->real) i (tr_tensor_diagonal_on_dart (e':B->A) d)` THEN
  X_GEN_TAC `u:B#num->real^2` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_DSPEC_DART_IMAGE) THEN
  REMOVE_THEN "lim" (MP_TAC o SPEC `(u:B#num->real^2) o tr_tensor_diagonal_on_dart (e:A->B)`) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`V:A->bool`; `W:B->bool`; `G:A#num->A#num`; `e:A->B`; `e':B->A`;
                     `[]:(A#num)list`; `u:B#num->real^2`] TR_TENSOR_DIAGONAL_MAP_FLOW_RENAME_IFF) THEN
      ASM_REWRITE_TAC[MAP; MEM];
      ASM_SMT_TAC[SUM_IMAGE; SUM_EQ; o_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART;
        tr_tensor_diagonal_on_dart; tr_tensor_diagonal_equiv]];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_TOTAL_AREA_COMP]]);;

let TR_TENSOR_DIAGONAL_DSPEC_PART_RENAME = prove
 (`!(V:A->bool) (W:B->bool) G e e' (p:A->I).
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\ tr_tensor_diagonal_map_part V G p
     ==> tr_tensor_diagonal_map_part W (tr_tensor_diagonal_map_rename G e e') (\w. p (e' w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_part] THEN STRIP_TAC THEN
  X_GEN_TAC `i:I` THEN
  SUBGOAL_THEN `tr_tensor_diagonal_equiv {v | v IN V /\ (p:A->I) v = i} {w | w IN W /\ p (e' w) = i}
                  (e:A->B) e'` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_equiv]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map {v | v IN V /\ (p:A->I) v = i}
                  (tr_tensor_diagonal_map_induce G (\v. p v = i))` ASSUME_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MAP_INDUCE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSPEC_PRECONN_GCONG THEN
  EXISTS_TAC `tr_tensor_diagonal_map_rename (tr_tensor_diagonal_map_induce G (\v. (p:A->I) v = i)) (e:A->B) e'` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_RENAME];
    REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART; IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`w:B`; `j:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_map_rename; tr_tensor_diagonal_map_induce; tr_tensor_diagonal_on_dart] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_equiv; TR_TENSOR_DIAGONAL_MAP_FLIP_IN];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_PRECONN_RENAME]]);;

let TR_TENSOR_DIAGONAL_DSPEC_ARCS_RENAME = prove
 (`!(V:A->bool) (W:B->bool) G e e' (p:A->I) s.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e'
     ==> tr_tensor_diagonal_map_arcs W (tr_tensor_diagonal_map_rename G e e') (\w. p (e' w)) s =
         tr_tensor_diagonal_map_arcs V G p s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tr_tensor_diagonal_map_arcs; EXTENSION; IN_ELIM_THM] THEN
  X_GEN_TAC `z:I#I` THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXISTS_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map_rename;
              tr_tensor_diagonal_on_dart] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_equiv; TR_TENSOR_DIAGONAL_MAP_FLIP_IN]);;

let TR_TENSOR_DIAGONAL_DSPEC_SPARSE_BACK = prove
 (`!(V:A->bool) (W:B->bool) G e e' k.
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e' /\
     tr_tensor_diagonal_map_sparse W (tr_tensor_diagonal_map_rename G e e') k
     ==> tr_tensor_diagonal_map_sparse V G k`,
  SMT_TAC[tr_tensor_diagonal_map_sparse; TR_TENSOR_DIAGONAL_DSPEC_ARCS_RENAME;
          TR_TENSOR_DIAGONAL_DSPEC_PART_RENAME]);;

(* ------------------------------------------------------------------------- *)
(* Panel certificates.                                                       *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_panel_cert_INDUCT,tr_tensor_diagonal_panel_cert_RECURSION = define_type
 "tr_tensor_diagonal_panel_cert =
    tr_tensor_diagonal_mk_panel_cert (A->bool) (((num)option#A)#(num->((num)option#A)#num)->bool)
                                     (A->num)";;

let tr_tensor_diagonal_panel_cert_alphabet = define
 `tr_tensor_diagonal_panel_cert_alphabet (tr_tensor_diagonal_mk_panel_cert (X:B->bool) ts nm) = X`;;

let tr_tensor_diagonal_panel_cert_test = define
 `tr_tensor_diagonal_panel_cert_test (tr_tensor_diagonal_mk_panel_cert (X:B->bool) ts nm) = ts`;;

let tr_tensor_diagonal_panel_cert_name = define
 `tr_tensor_diagonal_panel_cert_name (tr_tensor_diagonal_mk_panel_cert (X:B->bool) ts nm) = nm`;;

let tr_tensor_diagonal_panel_cert = new_definition
 `tr_tensor_diagonal_panel_cert M b (P:(B)tr_tensor_diagonal_panel_cert) <=>
    FINITE (tr_tensor_diagonal_panel_cert_alphabet P) /\
    CARD (tr_tensor_diagonal_panel_cert_alphabet P) <= (M + b + 2) EXP 1000 /\
    (!x. x IN tr_tensor_diagonal_panel_cert_alphabet P ==> tr_tensor_diagonal_panel_cert_name P x < M) /\
    (!(V:num->bool) G terminal.
       FINITE V /\ CARD V <= M /\ tr_tensor_diagonal_map_panel b V G terminal
       ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_panel_cert_alphabet P)
             (\c. !v. v IN V
                      ==> tr_tensor_diagonal_panel_cert_test P
                            (tr_tensor_diagonal_map_env G (\x. terminal x,c x) v))) /\
    (!(V:num->bool) G terminal c.
       FINITE V /\ tr_tensor_diagonal_map V G /\
       (!v i. v IN V /\ terminal v = SOME i ==> i < b) /\
       (?!v. v IN V /\ terminal v = SOME 0) /\
       (!v. v IN V ==> c v IN tr_tensor_diagonal_panel_cert_alphabet P) /\
       (!v. v IN V ==> tr_tensor_diagonal_panel_cert_test P (tr_tensor_diagonal_map_env G (\x. terminal x,c x) v))
       ==> tr_tensor_diagonal_map_panel b V G terminal /\
           (!v w. v IN V /\ w IN V /\
                  tr_tensor_diagonal_panel_cert_name P (c v) = tr_tensor_diagonal_panel_cert_name P (c w)
                  ==> v = w) /\
           CARD V <= M) /\
    (!(V:num->bool) G terminal c v.
       FINITE V /\ tr_tensor_diagonal_map V G /\
       (!v i. v IN V /\ terminal v = SOME i ==> i < b) /\
       (!v. v IN V ==> c v IN tr_tensor_diagonal_panel_cert_alphabet P) /\
       (!v. v IN V ==> tr_tensor_diagonal_panel_cert_test P (tr_tensor_diagonal_map_env G (\x. terminal x,c x) v)) /\
       v IN V
       ==> ?w. w IN V /\ terminal w = SOME 0)`;;

(* The conditions valid, sound and rooted for vertex sets of any type.       *)

(* Transport of local certificates (auxiliary lemmas).                       *)

let tr_tensor_diagonal_dspec_has_const name tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = name)) tm;;

let TR_TENSOR_DIAGONAL_DSPEC_ENV_RENAME_ALL = prove
 (`!(V:A->bool) (W:B->bool) G e e' (L:A->C) (T:C#(num->C#num)->bool).
     tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_equiv V W e e'
     ==> ((!w. w IN W ==> T (tr_tensor_diagonal_map_env (tr_tensor_diagonal_map_rename G e e') (\x. L (e' x)) w)) <=>
          (!v. v IN V ==> T (tr_tensor_diagonal_map_env G L v)))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_RENAME_ENV; TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR; o_THM;
    tr_tensor_diagonal_equiv]);;

let TR_TENSOR_DIAGONAL_DSPEC_UNIQUE_VERTEX = prove
 (`!(V:A->bool) (W:B->bool) e e' (X:C->bool) P Q.
     tr_tensor_diagonal_equiv V W e e' /\ tr_tensor_diagonal_unique_labelling W X Q /\
     (!c. P c <=> Q (\w. c (e' w))) /\
     (!c c'. (!w. w IN W ==> c w = c' w) ==> (Q c <=> Q c'))
     ==> tr_tensor_diagonal_unique_labelling V X P`,
  REWRITE_TAC[tr_tensor_diagonal_unique_labelling; tr_tensor_diagonal_equiv] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2"))
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `c0:B->C` (CONJUNCTS_THEN2 (LABEL_TAC "c0X")
         (CONJUNCTS_THEN2 (LABEL_TAC "Qc0") (LABEL_TAC "uniq"))))
      (CONJUNCTS_THEN2 (LABEL_TAC "HP") (LABEL_TAC "HQ")))) THEN
  EXISTS_TAC `\v:A. (c0:B->C) (e v)` THEN ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_DSPEC_UNIQUE_ALPHABET = prove
 (`!(V:A->bool) (X:B->bool) (Y:C->bool) e e' P Q.
     tr_tensor_diagonal_equiv X Y e e' /\ tr_tensor_diagonal_unique_labelling V X P /\
     (!c. (!v. v IN V ==> c v IN Y) ==> (Q c <=> P (\v. e' (c v)))) /\
     (!c c'. (!v. v IN V ==> c v = c' v) ==> (P c <=> P c'))
     ==> tr_tensor_diagonal_unique_labelling V Y Q`,
  REWRITE_TAC[tr_tensor_diagonal_unique_labelling; tr_tensor_diagonal_equiv] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2"))
    (CONJUNCTS_THEN2
      (X_CHOOSE_THEN `c0:A->B` (CONJUNCTS_THEN2 (LABEL_TAC "c0X")
         (CONJUNCTS_THEN2 (LABEL_TAC "Pc0") (LABEL_TAC "uniq"))))
      (CONJUNCTS_THEN2 (LABEL_TAC "HQ") (LABEL_TAC "HP")))) THEN
  EXISTS_TAC `\v:A. (e:B->C) (c0 v)` THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_PANEL_CERT_VALID_ANY = prove
 (`!M b (P:(B)tr_tensor_diagonal_panel_cert) (V:A->bool) G terminal.
     tr_tensor_diagonal_panel_cert M b P /\
     FINITE V /\ CARD V <= M /\ tr_tensor_diagonal_map_panel b V G terminal
     ==> tr_tensor_diagonal_unique_labelling V (tr_tensor_diagonal_panel_cert_alphabet P)
           (\c. !v. v IN V
                    ==> tr_tensor_diagonal_panel_cert_test P
                          (tr_tensor_diagonal_map_env G (\x. terminal x,c x) v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o funpow 3 CONJUNCT2 o
    GEN_REWRITE_RULE I [tr_tensor_diagonal_panel_cert]) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:A->num` (X_CHOOSE_TAC `e':num->A`) o
    MATCH_MP TR_TENSOR_DIAGONAL_DSPEC_FINITE_EQUIV) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map V (G:A#num->A#num)` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_map_panel]; ALL_TAC] THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map {i:num | i < CARD (V:A->bool)}
                  (tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e')` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_RENAME];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`V:A->bool`; `{i:num | i < CARD (V:A->bool)}`; `e:A->num`; `e':num->A`]
                      TR_TENSOR_DIAGONAL_DSPEC_UNIQUE_VERTEX) THEN
  EXISTS_TAC
    `\c':num->B. !w. w IN {i:num | i < CARD (V:A->bool)}
                     ==> tr_tensor_diagonal_panel_cert_test (P:(B)tr_tensor_diagonal_panel_cert)
                           (tr_tensor_diagonal_map_env (tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e')
                              (\x. (terminal:A->num option) (e' x),c' x) w)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL
      [`{i:num | i < CARD (V:A->bool)}`; `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`;
       `\w:num. (terminal:A->num option) (e' w)`]) THEN
    ASM_SMT_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; TR_TENSOR_DIAGONAL_MAP_PANEL_RENAME; o_DEF];
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSPEC_ENV_RENAME_ALL];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR]]);;

let TR_TENSOR_DIAGONAL_PANEL_CERT_SOUND_ANY = prove
 (`!M b (P:(B)tr_tensor_diagonal_panel_cert) (V:A->bool) G terminal c.
     tr_tensor_diagonal_panel_cert M b P /\
     FINITE V /\ tr_tensor_diagonal_map V G /\
     (!v i. v IN V /\ terminal v = SOME i ==> i < b) /\
     (?!v. v IN V /\ terminal v = SOME 0) /\
     (!v. v IN V ==> c v IN tr_tensor_diagonal_panel_cert_alphabet P) /\
     (!v. v IN V ==> tr_tensor_diagonal_panel_cert_test P (tr_tensor_diagonal_map_env G (\x. terminal x,c x) v))
     ==> tr_tensor_diagonal_map_panel b V G terminal /\
         (!v w. v IN V /\ w IN V /\
                tr_tensor_diagonal_panel_cert_name P (c v) = tr_tensor_diagonal_panel_cert_name P (c w)
                ==> v = w) /\
         CARD V <= M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_panel_cert] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:A->num` (X_CHOOSE_TAC `e':num->A`) o
    MATCH_MP TR_TENSOR_DIAGONAL_DSPEC_FINITE_EQUIV) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`{i:num | i < CARD (V:A->bool)}`; `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`;
     `\w:num. (terminal:A->num option) (e' w)`; `\w:num. (c:A->B) (e' w)`] o
    check (fun th -> tr_tensor_diagonal_dspec_has_const "tr_tensor_diagonal_map_panel" (concl th))) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; TR_TENSOR_DIAGONAL_MAP_RENAME] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `tr_tensor_diagonal_equiv (V:A->bool) {i:num | i < CARD V} e e'` THEN
      REWRITE_TAC[tr_tensor_diagonal_equiv] THEN ASM_MESON_TAC[];
      UNDISCH_TAC `?!v:A. v IN V /\ terminal v = SOME 0` THEN
      UNDISCH_TAC `tr_tensor_diagonal_equiv (V:A->bool) {i:num | i < CARD V} e e'` THEN
      REWRITE_TAC[tr_tensor_diagonal_equiv; EXISTS_UNIQUE_THM] THEN SMT_TAC[];
      UNDISCH_TAC `tr_tensor_diagonal_equiv (V:A->bool) {i:num | i < CARD V} e e'` THEN
      REWRITE_TAC[tr_tensor_diagonal_equiv] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSPEC_ENV_RENAME_ALL]];
    STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`b:num`; `{i:num | i < CARD (V:A->bool)}`; `V:A->bool`;
                     `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`; `e':num->A`; `e:A->num`;
                     `\w:num. (terminal:A->num option) (e' w)`] TR_TENSOR_DIAGONAL_MAP_PANEL_RENAME) THEN
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSPEC_EQUIV_SYM] THEN
      MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSPEC_PANEL_CONG THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSPEC_RENAME_RENAME];
        REWRITE_TAC[o_THM] THEN ASM_MESON_TAC[tr_tensor_diagonal_equiv]];
      REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(e:A->num) v`; `(e:A->num) w`]) THEN
      SUBGOAL_THEN `(e:A->num) v IN {i:num | i < CARD (V:A->bool)} /\ e w IN {i:num | i < CARD V} /\
                    (e':num->A) (e v) = v /\ e' (e w) = w` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[tr_tensor_diagonal_equiv]; ALL_TAC] THEN
      ASM_SMT_TAC[];
      UNDISCH_TAC `CARD {i:num | i < CARD (V:A->bool)} <= M` THEN REWRITE_TAC[CARD_NUMSEG_LT]]]);;

let TR_TENSOR_DIAGONAL_PANEL_CERT_ROOTED_ANY = prove
 (`!M b (P:(B)tr_tensor_diagonal_panel_cert) (V:A->bool) G terminal c v.
     tr_tensor_diagonal_panel_cert M b P /\
     FINITE V /\ tr_tensor_diagonal_map V G /\
     (!v i. v IN V /\ terminal v = SOME i ==> i < b) /\
     (!v. v IN V ==> c v IN tr_tensor_diagonal_panel_cert_alphabet P) /\
     (!v. v IN V ==> tr_tensor_diagonal_panel_cert_test P (tr_tensor_diagonal_map_env G (\x. terminal x,c x) v)) /\
     v IN V
     ==> ?w. w IN V /\ terminal w = SOME 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_panel_cert] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:A->num` (X_CHOOSE_TAC `e':num->A`) o
    MATCH_MP TR_TENSOR_DIAGONAL_DSPEC_FINITE_EQUIV) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_map {i:num | i < CARD (V:A->bool)}
                  (tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e')` ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MAP_RENAME];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
    [`{i:num | i < CARD (V:A->bool)}`; `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`;
     `\w:num. (terminal:A->num option) (e' w)`; `\w:num. (c:A->B) (e' w)`; `(e:A->num) v`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FINITE_NUMSEG_LT] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `tr_tensor_diagonal_equiv (V:A->bool) {i:num | i < CARD V} e e'` THEN
      REWRITE_TAC[tr_tensor_diagonal_equiv] THEN ASM_MESON_TAC[];
      UNDISCH_TAC `tr_tensor_diagonal_equiv (V:A->bool) {i:num | i < CARD V} e e'` THEN
      REWRITE_TAC[tr_tensor_diagonal_equiv] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_DSPEC_ENV_RENAME_ALL];
      UNDISCH_TAC `tr_tensor_diagonal_equiv (V:A->bool) {i:num | i < CARD V} e e'` THEN
      REWRITE_TAC[tr_tensor_diagonal_equiv] THEN ASM_MESON_TAC[]];
    UNDISCH_TAC `tr_tensor_diagonal_equiv (V:A->bool) {i:num | i < CARD V} e e'` THEN
    REWRITE_TAC[tr_tensor_diagonal_equiv] THEN MESON_TAC[]]);;

(* A certificate over any alphabet type gives one over numbers.              *)

let TR_TENSOR_DIAGONAL_PANEL_CERT_TO_NUM = prove
 (`!M b (P:(B)tr_tensor_diagonal_panel_cert).
     tr_tensor_diagonal_panel_cert M b P
     ==> ?P':(num)tr_tensor_diagonal_panel_cert.
           tr_tensor_diagonal_panel_cert M b P' /\
           CARD (tr_tensor_diagonal_panel_cert_alphabet P') = CARD (tr_tensor_diagonal_panel_cert_alphabet P)`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `X = tr_tensor_diagonal_panel_cert_alphabet (P:(B)tr_tensor_diagonal_panel_cert)` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_panel_cert] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    tr_tensor_diagonal_dspec_has_const "tr_tensor_diagonal_map_panel"
      (concl th) &&
    not (tr_tensor_diagonal_dspec_has_const
           "tr_tensor_diagonal_unique_labelling" (concl th)))) THEN
  DISCH_THEN(fun sound ->
  FIRST_ASSUM(X_CHOOSE_THEN `e:B->num` (X_CHOOSE_TAC `e':num->B`) o
    MATCH_MP TR_TENSOR_DIAGONAL_DSPEC_FINITE_EQUIV) THEN
  SUBGOAL_THEN `(!y. y IN {i:num | i < CARD (X:B->bool)} ==> (e':num->B) y IN X)` ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_equiv (X:B->bool) {i:num | i < CARD X} e e'` THEN
    REWRITE_TAC[tr_tensor_diagonal_equiv] THEN MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `tr_tensor_diagonal_mk_panel_cert {i:num | i < CARD (X:B->bool)}
                (\z. tr_tensor_diagonal_panel_cert_test (P:(B)tr_tensor_diagonal_panel_cert)
                       (tr_tensor_diagonal_env_map (\p:(num)option#num. FST p,(e':num->B) (SND p)) z))
                (\y. tr_tensor_diagonal_panel_cert_name P (e' y))` THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_panel_cert_alphabet; tr_tensor_diagonal_panel_cert_test;
    tr_tensor_diagonal_panel_cert_name; TR_TENSOR_DIAGONAL_MAP_ENV_MAP; FINITE_NUMSEG_LT;
    CARD_NUMSEG_LT] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [`V:num->bool`; `X:B->bool`; `{i:num | i < CARD (X:B->bool)}`; `e:B->num`; `e':num->B`]
                  TR_TENSOR_DIAGONAL_DSPEC_UNIQUE_ALPHABET) THEN
    EXISTS_TAC `\c:num->B. !v. v IN V
                   ==> tr_tensor_diagonal_panel_cert_test (P:(B)tr_tensor_diagonal_panel_cert)
                         (tr_tensor_diagonal_map_env G (\x. (terminal:num->num option) x,c x) v)` THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `tr_tensor_diagonal_map V (G:num#num->num#num)` ASSUME_TAC THENL
     [FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o
        GEN_REWRITE_RULE I [tr_tensor_diagonal_map_panel]);
      ALL_TAC] THEN
    SUBGOAL_THEN `!v. v IN V ==> tr_tensor_diagonal_map_env G (\x. (terminal:num->num option) x,(c:num->B) x) v =
                                 tr_tensor_diagonal_map_env G (\x. terminal x,c' x) v`
      (fun th -> SIMP_TAC[th]) THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ENV_CONGR THEN
    EXISTS_TAC `V:num->bool` THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`V:num->bool`; `G:num#num->num#num`;
                  `terminal:num->num option`;
                  `\v:num. (e':num->B) (c v)`] sound) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`V:num->bool`; `G:num#num->num#num`; `terminal:num->num option`;
                                  `\v:num. (e':num->B) (c v)`; `v:num`]) THEN
    ASM_SIMP_TAC[] THEN MESON_TAC[]]));;
