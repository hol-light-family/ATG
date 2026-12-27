(* ------------------------------------------------------------------------- *)
(* Factorization of configurations through windows: a cut deck is a deck     *)
(* whose valid configurations come with a good partition into small parts.   *)
(* A descriptor of a part is a multiset of at most cap records that can be   *)
(* laid out as a window (connected, open lift, boundary recognized by the    *)
(* socket peers, a leader carrying the part name); every configuration       *)
(* expands uniquely into distinct descriptors                                *)
(* (TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_COVER, _CUT_DECK_UNIQUE); an exhibit *)
(* indexes the parts and wires their stubs, giving bounds and the            *)
(* factorization of the weight over boundary data                            *)
(* (TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_WEIGHT). A catalog of        *)
(* alternative windows per descriptor defines a new deck                     *)
(* (tr_tensor_diagonal_grammar_cut_deck_catalog_output) whose configurations *)
(* over an old one are exactly the choices of one alternative per part       *)
(* (TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_EQUIV), with additive        *)
(* accounting.                                                               *)
(*                                                                           *)
(* Encoding (conventions of Tensor/tr_tensor_diagonal_grammar_knit.ml,       *)
(* Tensor/tr_tensor_diagonal_grammar_project.ml,                             *)
(* Tensor/tr_tensor_diagonal_disk_window.ml and                              *)
(* Tensor/tr_tensor_diagonal_grammar_zipper.ml):                             *)
(* - A cut deck is a define_type record (deck, name, part, peer) of type     *)
(*   (D,I,K,R,S)tr_tensor_diagonal_grammar_cut_deck: R records, K socket     *)
(*   keys, D statistics, S local states (shared by all rules, as in the      *)
(*   decks of Tensor/tr_tensor_diagonal_grammar_project.ml), I the part      *)
(*   names (the whole type I: no carrier is needed). Validity                *)
(*   tr_tensor_diagonal_grammar_cut_deck b rate cap L: the deck validity,    *)
(*   the peer of the first key of every socket of a record is the part of    *)
(*   the record, and the guarantee over finite vertex sets of numbers (form  *)
(*   for vertex sets of any type:                                            *)
(*   TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_GUARANTEE_ANY).                     *)
(*   tr_tensor_diagonal_grammar_cut_deck_knit L is the knit of the deck of   *)
(*   L.                                                                      *)
(* - Windows of layouts and alternatives have vertices in num                *)
(*   (TR_TENSOR_DIAGONAL_WINDOW_RENAME moves windows). A layout is a record  *)
(*   (k, W, row, id) with the validity                                       *)
(*   tr_tensor_diagonal_grammar_cut_deck_layout b cap L a: the conditions on *)
(*   the layout and the typing of W (a window for b and k) and of row        *)
(*   (records of L).                                                         *)
(* - The descriptors are the set                                             *)
(*   tr_tensor_diagonal_grammar_cut_deck_desc b cap L of multisets of        *)
(*   records laid out by some valid layout;                                  *)
(*   tr_tensor_diagonal_grammar_cut_deck_desc_layout is the choice of a      *)
(*   layout; tr_tensor_diagonal_grammar_cut_deck_desc_k, _desc_W, _desc_row, *)
(*   _desc_edge, _desc_value are functions of the descriptor. Size, terms,   *)
(*   mass and cost of a descriptor are tr_tensor_diagonal_mcard,             *)
(*   tr_tensor_diagonal_knit_terms, _knit_mass, _knit_cost of it (no new     *)
(*   constants).                                                             *)
(* - Multisets of descriptors are count functions (R->num)->num;             *)
(*   tr_tensor_diagonal_grammar_cut_deck_flat p is                           *)
(*   tr_tensor_diagonal_mbind p (identity).                                  *)
(* - Presentations by a family d of descriptors take an index set Ix;        *)
(*   tr_tensor_diagonal_grammar_cut_deck_arity, _windows, _present, _stubs   *)
(*   take b cap L d. An exhibit is the predicate                             *)
(*   tr_tensor_diagonal_grammar_cut_deck_exhibit b cap L c Ix d wir on the   *)
(*   data (finite index set Ix, family d, wiring wir with                    *)
(*   tr_tensor_diagonal_window_wiring);                                      *)
(*   TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT produces index sets of num. *)
(*   tr_tensor_diagonal_grammar_cut_deck_exhibit_data is the boundary set    *)
(*   tr_tensor_diagonal_window_boundary of                                   *)
(*   Tensor/tr_tensor_diagonal_grammar_zipper.ml.                            *)
(* - An alternative for a descriptor d is a record (W, bit, heat, rule, e)   *)
(*   over the state type T of its rules, with the validity                   *)
(*   tr_tensor_diagonal_grammar_cut_deck_alt b cap L d a (window typing,     *)
(*   tr_tensor_diagonal_window_subs against the window of d, the             *)
(*   observations of d, valid local rules, weights of absolute value at      *)
(*   most 1). TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_ALT_RESTATE moves an       *)
(*   alternative to states in num. A catalog is a record (count, alt,        *)
(*   charge) of type (E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog,     *)
(*   valid when its alternatives are valid.                                  *)
(*   tr_tensor_diagonal_grammar_cut_deck_catalog_J, _catalog_Tag,            *)
(*   _catalog_R, _catalog_choices are sets (_catalog_tag, in lower case, is  *)
(*   a function); _catalog_win, _catalog_edge, _catalog_bit,                 *)
(*   _catalog_terminal, _catalog_sock, _catalog_before, _catalog_after,      *)
(*   _catalog_back, _catalog_expand are functions.                           *)
(*   tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C is a deck  *)
(*   (records of type ((R->num)#num)#num, keys                               *)
(*   tr_tensor_diagonal_grammar_zipper_key over K, statistics E, states T);  *)
(*   its validity is TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_OUTPUT. The *)
(*   charge of a tag stands at one chosen vertex of its window.              *)
(* - TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_EQUIV is a BIJ between the  *)
(*   choices and the new configurations over c. Configurations of the decks  *)
(*   are members of tr_tensor_diagonal_knit_cfg; the typing hypotheses       *)
(*   (validity of the cut deck, of the catalog, configurations, families of  *)
(*   descriptors, choices, multisets over descriptors or tags) are explicit. *)
(* - TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_BOUND cites                 *)
(*   TR_TENSOR_DIAGONAL_MAP_PANEL_SPARSE, the consequence for panels of      *)
(*   TR_TENSOR_DIAGONAL_SPARSE_GENUS_ASSEMBLY_STEP. The existence of open    *)
(*   lifts for vertex sets of any type,                                      *)
(*   TR_TENSOR_DIAGONAL_HAS_OPEN_LIFT_ANY, is proved here in front of its    *)
(*   use and cites TR_TENSOR_DIAGONAL_HAS_OPEN_LIFT_ASSEMBLY_STEP. For these *)
(*   theorems this file also needs                                           *)
(*   Tensor/tr_tensor_diagonal_disk_routing.ml.                              *)
(* Arithmetic priority: prioritize_num.                                      *)
(* ------------------------------------------------------------------------- *)
(* Pruned for this repository: 135 of 136 theorems of this file are kept.    *)

type_invention_error := false;;
needs "Tensor/tr_tensor_diagonal_disk_spec.ml";;
needs "Tensor/tr_tensor_diagonal_grammar_zipper.ml";;
needs "Tensor/tr_tensor_diagonal_disk_routing.ml";;
prioritize_real();;
prioritize_complex();;
prioritize_num();;
type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Cut decks.                                                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_cut_deck_INDUCT,tr_tensor_diagonal_grammar_cut_deck_RECURSION = define_type
 "tr_tensor_diagonal_grammar_cut_deck =
    tr_tensor_diagonal_grammar_mk_cut_deck ((R,K,D,S)tr_tensor_diagonal_deck) (R->I) (R->I) (K->I)";;

let tr_tensor_diagonal_grammar_cut_deck_deck = define
 `tr_tensor_diagonal_grammar_cut_deck_deck
    (tr_tensor_diagonal_grammar_mk_cut_deck (L:(R,K,D,S)tr_tensor_diagonal_deck) (nm:R->I) pt (pr:K->I)) = L`;;

let tr_tensor_diagonal_grammar_cut_deck_name = define
 `tr_tensor_diagonal_grammar_cut_deck_name
    (tr_tensor_diagonal_grammar_mk_cut_deck (L:(R,K,D,S)tr_tensor_diagonal_deck) (nm:R->I) pt (pr:K->I)) = nm`;;

let tr_tensor_diagonal_grammar_cut_deck_part = define
 `tr_tensor_diagonal_grammar_cut_deck_part
    (tr_tensor_diagonal_grammar_mk_cut_deck (L:(R,K,D,S)tr_tensor_diagonal_deck) (nm:R->I) pt (pr:K->I)) = pt`;;

let tr_tensor_diagonal_grammar_cut_deck_peer = define
 `tr_tensor_diagonal_grammar_cut_deck_peer
    (tr_tensor_diagonal_grammar_mk_cut_deck (L:(R,K,D,S)tr_tensor_diagonal_deck) (nm:R->I) pt (pr:K->I)) = pr`;;

(* The type of a cut deck, with its type variables D, I, K, R, S.            *)
new_type_abbrev("cut_deck",`:(D,I,K,R,S)tr_tensor_diagonal_grammar_cut_deck`);;

let tr_tensor_diagonal_grammar_cut_deck_knit = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck) =
    tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_deck L)`;;

let tr_tensor_diagonal_grammar_cut_deck = new_definition
 `tr_tensor_diagonal_grammar_cut_deck b rate cap (L:cut_deck) <=>
    tr_tensor_diagonal_deck b (tr_tensor_diagonal_grammar_cut_deck_deck L) /\
    (!r p. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit L) /\ p < 4
           ==> tr_tensor_diagonal_grammar_cut_deck_peer L
                 (FST (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L) r p)) =
               tr_tensor_diagonal_grammar_cut_deck_part L r) /\
    (!(V:num->bool) (x:num->bool) f G.
       FINITE V /\
       tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_grammar_cut_deck_knit L) x (tr_tensor_diagonal_multiset_tab V f) /\
       tr_tensor_diagonal_map V G /\
       tr_tensor_diagonal_map_match V G
         (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L)) f)
       ==> (!u v. u IN V /\ v IN V /\
                  tr_tensor_diagonal_grammar_cut_deck_name L (f u) = tr_tensor_diagonal_grammar_cut_deck_name L (f v)
                  ==> u = v) /\
           tr_tensor_diagonal_cut V G (\v. tr_tensor_diagonal_grammar_cut_deck_name L (f v))
             (\v. tr_tensor_diagonal_grammar_cut_deck_part L (f v)) rate cap)`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_GUARANTEE_ANY = prove
 (`!b rate cap (L:cut_deck) (V:A->bool) x f G.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ FINITE V /\
     tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_grammar_cut_deck_knit L) x (tr_tensor_diagonal_multiset_tab V f) /\
     tr_tensor_diagonal_map V G /\
     tr_tensor_diagonal_map_match V G
       (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L)) f)
     ==> (!u v. u IN V /\ v IN V /\
                tr_tensor_diagonal_grammar_cut_deck_name L (f u) = tr_tensor_diagonal_grammar_cut_deck_name L (f v)
                ==> u = v) /\
         tr_tensor_diagonal_cut V G (\v. tr_tensor_diagonal_grammar_cut_deck_name L (f v))
           (\v. tr_tensor_diagonal_grammar_cut_deck_part L (f v)) rate cap`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_NUM_COPY_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`W:num->bool`; `x:num->bool`; `\w:num. (f:A->R) ((e':num->A) w)`;
                              `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`] o
    CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[tr_tensor_diagonal_grammar_cut_deck]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_REINDEX;
        TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_SYM];
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ISPECL [`V:A->bool`; `W:num->bool`; `G:A#num->A#num`; `e:A->num`; `e':num->A`;
                     `tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock
                        (tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck))) (f:A->R)`]
        TR_TENSOR_DIAGONAL_MAP_MATCH_RENAME) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM; tr_tensor_diagonal_on_ports; tr_tensor_diagonal_on_dart]];
    ALL_TAC] THEN
  TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_EQUIV_FACTS_TAC THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_SEPARATOR_SPEC_ISO_CUT]);;

let tr_tensor_diagonal_grammar_cut_deck_outer = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_outer (L:cut_deck) (s:K#K) <=>
    ~(tr_tensor_diagonal_grammar_cut_deck_peer L (FST s) = tr_tensor_diagonal_grammar_cut_deck_peer L (SND s))`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_OUTER_IFF = prove
 (`!b rate cap (L:cut_deck) (V:A->bool) G f d.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> f v IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit L)) /\
     tr_tensor_diagonal_map_match V G
       (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L)) f) /\
     d IN tr_tensor_diagonal_dart V
     ==> (tr_tensor_diagonal_grammar_cut_deck_outer L
            (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L)) f d) <=>
          ~(tr_tensor_diagonal_grammar_cut_deck_part L (f (FST d)) =
            tr_tensor_diagonal_grammar_cut_deck_part L (f (FST (G d)))))`,
  ASM_SMT_TAC[tr_tensor_diagonal_map; tr_tensor_diagonal_map_match; tr_tensor_diagonal_on_ports;
    tr_tensor_diagonal_grammar_cut_deck_outer; tr_tensor_diagonal_swap;
    TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_grammar_cut_deck]);;

(* ------------------------------------------------------------------------- *)
(* Layouts and descriptors.                                                  *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_cut_deck_layout_INDUCT,tr_tensor_diagonal_grammar_cut_deck_layout_RECURSION =
  define_type
 "tr_tensor_diagonal_grammar_cut_deck_layout =
    tr_tensor_diagonal_grammar_cut_deck_mk_layout num ((num)tr_tensor_diagonal_window) (num->R) I";;

let tr_tensor_diagonal_grammar_cut_deck_layout_k = define
 `tr_tensor_diagonal_grammar_cut_deck_layout_k
    (tr_tensor_diagonal_grammar_cut_deck_mk_layout k (W:(num)tr_tensor_diagonal_window) (rw:num->R) (id:I)) = k`;;

let tr_tensor_diagonal_grammar_cut_deck_layout_W = define
 `tr_tensor_diagonal_grammar_cut_deck_layout_W
    (tr_tensor_diagonal_grammar_cut_deck_mk_layout k (W:(num)tr_tensor_diagonal_window) (rw:num->R) (id:I)) = W`;;

let tr_tensor_diagonal_grammar_cut_deck_layout_row = define
 `tr_tensor_diagonal_grammar_cut_deck_layout_row
    (tr_tensor_diagonal_grammar_cut_deck_mk_layout k (W:(num)tr_tensor_diagonal_window) (rw:num->R) (id:I)) = rw`;;

let tr_tensor_diagonal_grammar_cut_deck_layout_id = define
 `tr_tensor_diagonal_grammar_cut_deck_layout_id
    (tr_tensor_diagonal_grammar_cut_deck_mk_layout k (W:(num)tr_tensor_diagonal_window) (rw:num->R) (id:I)) = id`;;

let tr_tensor_diagonal_grammar_cut_deck_layout = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_layout b cap (L:cut_deck)
     (a:(I,R)tr_tensor_diagonal_grammar_cut_deck_layout) <=>
    tr_tensor_diagonal_window b (tr_tensor_diagonal_grammar_cut_deck_layout_k a)
      (tr_tensor_diagonal_grammar_cut_deck_layout_W a) /\
    (!v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_layout_W a)
         ==> tr_tensor_diagonal_grammar_cut_deck_layout_row a v IN
             tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit L)) /\
    (!v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_layout_W a)
         ==> tr_tensor_diagonal_grammar_cut_deck_part L (tr_tensor_diagonal_grammar_cut_deck_layout_row a v) =
             tr_tensor_diagonal_grammar_cut_deck_layout_id a) /\
    (?v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_layout_W a) /\
         tr_tensor_diagonal_grammar_cut_deck_name L (tr_tensor_diagonal_grammar_cut_deck_layout_row a v) =
         tr_tensor_diagonal_grammar_cut_deck_layout_id a) /\
    (!v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_layout_W a)
         ==> tr_tensor_diagonal_window_terminal (tr_tensor_diagonal_grammar_cut_deck_layout_W a) v =
             tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_grammar_cut_deck_knit L)
               (tr_tensor_diagonal_grammar_cut_deck_layout_row a v)) /\
    CARD (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_layout_W a)) <= cap /\
    (!d. d IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_layout_W a))
         ==> (tr_tensor_diagonal_grammar_cut_deck_outer L
                (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L))
                   (tr_tensor_diagonal_grammar_cut_deck_layout_row a) d) <=>
              ?s. s < tr_tensor_diagonal_grammar_cut_deck_layout_k a /\
                  tr_tensor_diagonal_window_stub (tr_tensor_diagonal_grammar_cut_deck_layout_W a) s = d)) /\
    tr_tensor_diagonal_window_inside (tr_tensor_diagonal_grammar_cut_deck_layout_k a)
      (tr_tensor_diagonal_grammar_cut_deck_layout_W a)
      (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L))
         (tr_tensor_diagonal_grammar_cut_deck_layout_row a)) /\
    tr_tensor_diagonal_map_open_lift (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_layout_W a))
      (tr_tensor_diagonal_window_G (tr_tensor_diagonal_grammar_cut_deck_layout_W a))
      (list_of_seq (tr_tensor_diagonal_window_stub (tr_tensor_diagonal_grammar_cut_deck_layout_W a))
         (tr_tensor_diagonal_grammar_cut_deck_layout_k a)) /\
    ((!v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_layout_W a)
          ==> tr_tensor_diagonal_window_terminal (tr_tensor_diagonal_grammar_cut_deck_layout_W a) v = NONE)
     ==> 0 < tr_tensor_diagonal_grammar_cut_deck_layout_k a)`;;

let tr_tensor_diagonal_grammar_cut_deck_desc = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_desc b cap (L:cut_deck) =
    {m:R->num | ?a:(I,R)tr_tensor_diagonal_grammar_cut_deck_layout.
                  tr_tensor_diagonal_grammar_cut_deck_layout b cap L a /\
                  tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_layout_W a))
                    (tr_tensor_diagonal_grammar_cut_deck_layout_row a) = m}`;;

let tr_tensor_diagonal_grammar_cut_deck_desc_layout = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap (L:cut_deck) (d:R->num) =
    @a:(I,R)tr_tensor_diagonal_grammar_cut_deck_layout.
       tr_tensor_diagonal_grammar_cut_deck_layout b cap L a /\
       tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_layout_W a))
         (tr_tensor_diagonal_grammar_cut_deck_layout_row a) = d`;;

let tr_tensor_diagonal_grammar_cut_deck_desc_k = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_desc_k b cap (L:cut_deck) (d:R->num) =
    tr_tensor_diagonal_grammar_cut_deck_layout_k (tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap L d)`;;

let tr_tensor_diagonal_grammar_cut_deck_desc_W = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_desc_W b cap (L:cut_deck) (d:R->num) =
    tr_tensor_diagonal_grammar_cut_deck_layout_W (tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap L d)`;;

let tr_tensor_diagonal_grammar_cut_deck_desc_row = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_desc_row b cap (L:cut_deck) (d:R->num) =
    tr_tensor_diagonal_grammar_cut_deck_layout_row (tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap L d)`;;

let TR_TENSOR_DIAGONAL_GREP_DESC_SPEC = prove
 (`!b cap (L:cut_deck) d.
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L
     ==> tr_tensor_diagonal_grammar_cut_deck_layout b cap L (tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap L d) /\
         tr_tensor_diagonal_multiset_tab
           (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_layout_W (tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap L d)))
           (tr_tensor_diagonal_grammar_cut_deck_layout_row (tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap L d)) = d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_desc; IN_ELIM_THM] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_desc_layout]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_LAYOUT_VALID = prove
 (`!b cap (L:cut_deck) d.
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L
     ==> tr_tensor_diagonal_grammar_cut_deck_layout b cap L (tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap L d)`,
  SIMP_TAC[TR_TENSOR_DIAGONAL_GREP_DESC_SPEC]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_TAB_ROW = prove
 (`!b cap (L:cut_deck) d.
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L
     ==> tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d))
           (tr_tensor_diagonal_grammar_cut_deck_desc_row b cap L d) = d`,
  SIMP_TAC[TR_TENSOR_DIAGONAL_GREP_DESC_SPEC; tr_tensor_diagonal_grammar_cut_deck_desc_W;
           tr_tensor_diagonal_grammar_cut_deck_desc_row]);;

let tr_tensor_diagonal_grammar_cut_deck_desc_edge = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_desc_edge b cap (L:cut_deck) (d:R->num) s =
    tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L))
      (tr_tensor_diagonal_grammar_cut_deck_desc_row b cap L d)
      (tr_tensor_diagonal_window_stub (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d) s)`;;

let TR_TENSOR_DIAGONAL_GREP_DESC_FACTS = prove
 (`!b cap (L:cut_deck) d.
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L
     ==> tr_tensor_diagonal_window b (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L d)
           (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d) /\
         FINITE (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d)) /\
         ~(tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d) = {}) /\
         (!v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d)
              ==> tr_tensor_diagonal_grammar_cut_deck_desc_row b cap L d v IN
                  tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit L)) /\
         (!v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d)
              ==> tr_tensor_diagonal_window_terminal (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d) v =
                  tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_grammar_cut_deck_knit L)
                    (tr_tensor_diagonal_grammar_cut_deck_desc_row b cap L d v)) /\
         CARD (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d)) <= cap /\
         CARD (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d)) =
         tr_tensor_diagonal_mcard d /\
         tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit L)) d`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_DESC_SPEC; tr_tensor_diagonal_grammar_cut_deck_desc_W;
    tr_tensor_diagonal_grammar_cut_deck_desc_row; tr_tensor_diagonal_grammar_cut_deck_desc_k;
    tr_tensor_diagonal_grammar_cut_deck_layout; tr_tensor_diagonal_window;
      TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB;
    TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_SMALL = prove
 (`!b cap (L:cut_deck) d.
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L ==> tr_tensor_diagonal_mcard d <= cap`,
  SMT_TAC[TR_TENSOR_DIAGONAL_GREP_DESC_FACTS]);;

let TR_TENSOR_DIAGONAL_GREP_CARD_DART = prove
 (`!V:A->bool. FINITE V ==> FINITE (tr_tensor_diagonal_dart V) /\ CARD (tr_tensor_diagonal_dart V) = CARD V * 4`,
  SIMP_TAC[tr_tensor_diagonal_dart; tr_tensor_diagonal_port; FINITE_CROSS; FINITE_NUMSEG_LT; CARD_CROSS;
           CARD_NUMSEG_LT]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_K_LE = prove
 (`!b cap (L:cut_deck) d.
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L
     ==> tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L d <= 4 * tr_tensor_diagonal_mcard d`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_DESC_FACTS) THEN
  REWRITE_TAC[tr_tensor_diagonal_window] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_window_stub (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap (L:cut_deck) d)`;
                 `{s:num | s < tr_tensor_diagonal_grammar_cut_deck_desc_k b cap (L:cut_deck) d}`;
                 `tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap (L:cut_deck) d))`;
                 `CARD (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap (L:cut_deck) d)) * 4`]
    TR_TENSOR_DIAGONAL_GZIP_INJ_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_CARD_DART) THEN
    SIMP_TAC[LE_REFL];
    REWRITE_TAC[CARD_NUMSEG_LT] THEN ARITH_TAC]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_SIZE_POS = prove
 (`!b cap (L:cut_deck) d.
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L ==> 0 < tr_tensor_diagonal_mcard d`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_DESC_FACTS; CARD_EQ_0]);;

let TR_TENSOR_DIAGONAL_GREP_DESC_SUPP = prove
 (`!b cap (L:cut_deck) d.
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L
     ==> tr_tensor_diagonal_msupp d =
         IMAGE (tr_tensor_diagonal_grammar_cut_deck_desc_row b cap L d)
               (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_DESC_FACTS; TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_TAB_ROW;
    TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_TERMS_ZERO = prove
 (`!b cap (L:cut_deck) d.
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L
     ==> (tr_tensor_diagonal_knit_terms (tr_tensor_diagonal_grammar_cut_deck_knit L) d = 0 <=>
          !v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d)
              ==> tr_tensor_diagonal_window_terminal (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d) v = NONE)`,
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GREP_DESC_FACTS; TR_TENSOR_DIAGONAL_KNIT_TERMS_ZERO;
    TR_TENSOR_DIAGONAL_GREP_DESC_SUPP; FORALL_IN_IMAGE]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_K_POS = prove
 (`!b cap (L:cut_deck) d.
     d IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L /\
     tr_tensor_diagonal_knit_terms (tr_tensor_diagonal_grammar_cut_deck_knit L) d = 0
     ==> 0 < tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L d`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_TERMS_ZERO;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_LAYOUT_VALID;
    tr_tensor_diagonal_grammar_cut_deck_layout; tr_tensor_diagonal_grammar_cut_deck_desc_k;
    tr_tensor_diagonal_grammar_cut_deck_desc_W]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CARD_DESC = prove
 (`!b rate cap (L:cut_deck).
     tr_tensor_diagonal_grammar_cut_deck b rate cap L
     ==> FINITE (tr_tensor_diagonal_grammar_cut_deck_desc b cap L) /\
         CARD (tr_tensor_diagonal_grammar_cut_deck_desc b cap L) <=
         (CARD (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit L)) + 1) EXP cap`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_FINITE_CARD_SOUP THEN
  EXISTS_TAC `\d:R->num. d` THEN ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck;
    tr_tensor_diagonal_deck;
    tr_tensor_diagonal_knit; tr_tensor_diagonal_grammar_cut_deck_knit;
      TR_TENSOR_DIAGONAL_GREP_DESC_FACTS]);;

(* ------------------------------------------------------------------------- *)
(* Existence of the decomposition.                                           *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GREP_CUT_KNIT = prove
 (`!b rate cap (L:cut_deck).
     tr_tensor_diagonal_grammar_cut_deck b rate cap L
     ==> tr_tensor_diagonal_knit b (tr_tensor_diagonal_grammar_cut_deck_knit L) /\
         tr_tensor_diagonal_deck b (tr_tensor_diagonal_grammar_cut_deck_deck L)`,
  SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck; tr_tensor_diagonal_deck; tr_tensor_diagonal_grammar_cut_deck_knit]);;

let TR_TENSOR_DIAGONAL_HAS_OPEN_LIFT_ANY = prove
 (`!(V:A->bool) G S.
     FINITE V /\ tr_tensor_diagonal_map V G /\ tr_tensor_diagonal_map_preconn V G /\
     (!d. d IN tr_tensor_diagonal_dart V /\ S d ==> G d = d)
     ==> ?k stub.
           (!i. i < k ==> stub i IN tr_tensor_diagonal_dart V) /\
           (!i j. i < k /\ j < k /\ stub i = stub j ==> i = j) /\
           (!d. d IN tr_tensor_diagonal_dart V ==> ((?i. i < k /\ stub i = d) <=> S d)) /\
           tr_tensor_diagonal_map_open_lift V G (list_of_seq stub k)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJ TR_TENSOR_DIAGONAL_HAS_OPEN_LIFT_ASSEMBLY_STEP) THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `e:A->num` (X_CHOOSE_TAC `e':num->A`) o
    MATCH_MP TR_TENSOR_DIAGONAL_DSPEC_FINITE_EQUIV) THEN
  SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_dart V
                    ==> tr_tensor_diagonal_on_dart (e:A->num) d IN tr_tensor_diagonal_dart {i:num | i < CARD (V:A->bool)} /\
                        tr_tensor_diagonal_on_dart e' (tr_tensor_diagonal_on_dart e d) = d`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_IN_DART;
     tr_tensor_diagonal_equiv];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d. d IN tr_tensor_diagonal_dart {i:num | i < CARD (V:A->bool)}
                    ==> tr_tensor_diagonal_on_dart (e':num->A) d IN tr_tensor_diagonal_dart V /\
                        tr_tensor_diagonal_on_dart e (tr_tensor_diagonal_on_dart e' d) = d`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_on_dart; TR_TENSOR_DIAGONAL_MAP_IN_DART;
     tr_tensor_diagonal_equiv];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`{i:num | i < CARD (V:A->bool)}`;
    `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`;
    `\d:num#num. (S:A#num->bool) (tr_tensor_diagonal_on_dart (e':num->A) d)`]) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG_LT] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_RENAME; TR_TENSOR_DIAGONAL_MAP_PRECONN_RENAME;
                  tr_tensor_diagonal_map_rename; tr_tensor_diagonal_on_dart];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `stub:num->num#num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `k:num` THEN EXISTS_TAC `\i:num. tr_tensor_diagonal_on_dart (e':num->A) ((stub:num->num#num) i)` THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    ASM_SMT_TAC[];
    MP_TAC(ISPECL [`{i:num | i < CARD (V:A->bool)}`; `V:A->bool`;
                   `tr_tensor_diagonal_map_rename (G:A#num->A#num) (e:A->num) e'`; `e':num->A`; `e:A->num`;
                   `list_of_seq (stub:num->num#num) k`] TR_TENSOR_DIAGONAL_MAP_OPEN_LIFT_RENAME) THEN
    ANTS_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSPEC_EQUIV_SYM; TR_TENSOR_DIAGONAL_MAP_RENAME;
       TR_TENSOR_DIAGONAL_MAP_MEM_LIST_OF_SEQ; TR_TENSOR_DIAGONAL_MAP_IN_DART];
      ALL_TAC] THEN
    REWRITE_TAC[MAP_LIST_OF_SEQ; o_DEF] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_DSPEC_OPEN_LIFT_GCONG;
      TR_TENSOR_DIAGONAL_DSPEC_RENAME_RENAME]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_REALIZE = prove
 (`!b rate cap (L:cut_deck) x (V:A->bool) f i.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ FINITE V /\
     tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_grammar_cut_deck_knit L) x (tr_tensor_diagonal_multiset_tab V f) /\
     (?v. v IN V /\ tr_tensor_diagonal_grammar_cut_deck_part L (f v) = i)
     ==> tr_tensor_diagonal_multiset_tab {v | v IN V /\ tr_tensor_diagonal_grammar_cut_deck_part L (f v) = i} f IN
         tr_tensor_diagonal_grammar_cut_deck_desc b cap L`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_CUT_KNIT) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck)`; `x:num->bool`;
                 `tr_tensor_diagonal_multiset_tab (V:A->bool) (f:A->R)`; `V:A->bool`; `f:A->R`]
    TR_TENSOR_DIAGONAL_KNIT_VALID_EXISTS_MATCH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `G:A#num->A#num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck)`; `x:num->bool`;
                 `tr_tensor_diagonal_multiset_tab (V:A->bool) (f:A->R)`; `V:A->bool`; `f:A->R`; `G:A#num->A#num`]
    TR_TENSOR_DIAGONAL_KNIT_VALID_SOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_GUARANTEE_ANY) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_cut] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `!v. v IN V ==> (f:A->R) v IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck)) x
                   (tr_tensor_diagonal_multiset_tab (V:A->bool) (f:A->R))` THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_knit_valid; tr_tensor_diagonal_multiset; TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP] THEN SET_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Vi = {v:A | v IN V /\ tr_tensor_diagonal_grammar_cut_deck_part (L:cut_deck) (f v) = i}` THEN
  ABBREV_TAC `Hi = tr_tensor_diagonal_map_induce (G:A#num->A#num)
                     (\v:A. tr_tensor_diagonal_grammar_cut_deck_part (L:cut_deck) (f v) = i)` THEN
  SUBGOAL_THEN `FINITE (Vi:A->bool) /\ tr_tensor_diagonal_map Vi Hi /\ tr_tensor_diagonal_map_preconn Vi Hi` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[FINITE_RESTRICT; TR_TENSOR_DIAGONAL_MAP_INDUCE; tr_tensor_diagonal_map_part];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Vi:A->bool`; `Hi:A#num->A#num`;
                 `\d:A#num. ~(tr_tensor_diagonal_grammar_cut_deck_part (L:cut_deck) ((f:A->R) (FST ((G:A#num->A#num) d))) = i)`]
    TR_TENSOR_DIAGONAL_HAS_OPEN_LIFT_ANY) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "Hi" THEN SIMP_TAC[tr_tensor_diagonal_map_induce];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `stub:num->A#num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!u:A. u IN Vi <=> u IN V /\ tr_tensor_diagonal_grammar_cut_deck_part (L:cut_deck) ((f:A->R) u) = i`
  ASSUME_TAC THENL [EXPAND_TAC "Vi" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!d:A#num. (Hi:A#num->A#num) d =
                  if tr_tensor_diagonal_grammar_cut_deck_part (L:cut_deck) ((f:A->R) (FST ((G:A#num->A#num) d))) = i
                  then G d else d`
  ASSUME_TAC THENL [EXPAND_TAC "Hi" THEN REWRITE_TAC[tr_tensor_diagonal_map_induce]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_map_panel; o_THM] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_map_panel" with _ -> false)) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_window b k
                  (tr_tensor_diagonal_mk_window (Vi:A->bool) Hi stub
                     (\u. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck)) ((f:A->R) u)))`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_window; tr_tensor_diagonal_window_V; tr_tensor_diagonal_window_G;
     tr_tensor_diagonal_window_stub; tr_tensor_diagonal_window_terminal];
    ALL_TAC] THEN
  UNDISCH_THEN
   `!i j. i < k /\ j < k /\ (stub:num->A#num) i = stub j ==> i = j`
   (K ALL_TAC) THEN
  MP_TAC(ISPEC `Vi:A->bool` TR_TENSOR_DIAGONAL_DSPEC_FINITE_EQUIV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A->num` (X_CHOOSE_THEN `e':num->A` ASSUME_TAC)) THEN
  ABBREV_TAC `X = {j:num | j < CARD (Vi:A->bool)}` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_equiv] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_equiv" with _ -> false)) THEN
  MP_TAC(ISPECL [`b:num`; `k:num`;
                 `tr_tensor_diagonal_mk_window (Vi:A->bool) Hi stub
                     (\u. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck)) ((f:A->R) u))`;
                 `X:num->bool`; `e:A->num`; `e':num->A`] TR_TENSOR_DIAGONAL_WINDOW_RENAME) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_window_V; tr_tensor_diagonal_window_G; tr_tensor_diagonal_window_stub] THEN
  STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_desc; IN_ELIM_THM] THEN
  EXISTS_TAC `tr_tensor_diagonal_grammar_cut_deck_mk_layout k
     (tr_tensor_diagonal_window_rename (tr_tensor_diagonal_mk_window (Vi:A->bool) Hi stub
        (\u. tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck)) ((f:A->R) u)))
        X e e')
     (\x. (f:A->R) ((e':num->A) x)) (i:I)` THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_layout; tr_tensor_diagonal_grammar_cut_deck_layout_k;
              tr_tensor_diagonal_grammar_cut_deck_layout_W; tr_tensor_diagonal_grammar_cut_deck_layout_row;
              tr_tensor_diagonal_grammar_cut_deck_layout_id] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_window_rename; tr_tensor_diagonal_window_V; tr_tensor_diagonal_window_G;
                              tr_tensor_diagonal_window_stub; tr_tensor_diagonal_window_terminal]) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_window_rename; tr_tensor_diagonal_window_V;
    tr_tensor_diagonal_window_G; tr_tensor_diagonal_window_stub;
    tr_tensor_diagonal_window_terminal] THEN
  SUBGOAL_THEN `!y. y IN X ==> (e':num->A) y IN V /\
                  tr_tensor_diagonal_grammar_cut_deck_part (L:cut_deck) ((f:A->R) (e' y)) = i /\
                  (e:A->num) (e' y) = y`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    ASM_SIMP_TAC[];
    ASM_SMT_TAC[];
    EXPAND_TAC "X" THEN REWRITE_TAC[CARD_NUMSEG_LT] THEN EXPAND_TAC "Vi" THEN
  FIRST_X_ASSUM(MATCH_ACCEPT_TAC o SPEC `i:I`);
    REWRITE_TAC[FORALL_PAIR_THM; TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN
  MAP_EVERY X_GEN_TAC [`y:num`; `q:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e':num->A) y IN Vi` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`b:num`; `rate:num`; `cap:num`; `L:cut_deck`; `V:A->bool`;
                 `G:A#num->A#num`; `f:A->R`; `((e':num->A) y, (q:num))`] TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_OUTER_IFF) THEN
  ASM_SMT_TAC[tr_tensor_diagonal_on_ports; TR_TENSOR_DIAGONAL_MAP_IN_DART;
    tr_tensor_diagonal_on_dart];
    REWRITE_TAC[tr_tensor_diagonal_window_inside; tr_tensor_diagonal_window_V;
      tr_tensor_diagonal_window_G; tr_tensor_diagonal_window_stub; FORALL_PAIR_THM;
      TR_TENSOR_DIAGONAL_MAP_IN_DART] THEN
  MAP_EVERY X_GEN_TAC [`y:num`; `q:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `((e':num->A) y, (q:num))` o check (fun th -> is_forall(concl th) &&
     free_in `stub:num->A#num` (concl th) &&
     can (find_term (fun t -> try fst(dest_const t) = "tr_tensor_diagonal_grammar_cut_deck_part" with _ -> false)) (concl th))) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map; tr_tensor_diagonal_map_rename;
    tr_tensor_diagonal_on_ports; tr_tensor_diagonal_on_dart; tr_tensor_diagonal_map_match];
    DISCH_TAC THEN REWRITE_TAC[LT_NZ] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!u:A. u IN V ==> u IN Vi` ASSUME_TAC THENL
   [X_GEN_TAC `u:A` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:A#num->A#num`; `v:A`; `u:A`; `\w:A. w IN Vi`] TR_TENSOR_DIAGONAL_MAP_REACH_INDUCT) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_map_preconn; TR_TENSOR_DIAGONAL_MAP_IN_DART;
      TR_TENSOR_DIAGONAL_MAP_FLIP_IN];
    ALL_TAC] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_knit];
    MP_TAC(ISPECL [`X:num->bool`; `Vi:A->bool`; `e':num->A`; `e:A->num`; `f:A->R`]
      TR_TENSOR_DIAGONAL_MULTISET_TAB_REINDEX) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THENL [EXPAND_TAC "X" THEN REWRITE_TAC[FINITE_NUMSEG_LT]; ALL_TAC] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_DSPEC_EQUIV_SYM THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let tr_tensor_diagonal_grammar_cut_deck_flat = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_flat (p:(R->num)->num) = tr_tensor_diagonal_mbind p (\d:R->num. d)`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_COVER = prove
 (`!b rate cap (L:cut_deck) x c.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\
     c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit L) x
     ==> ?p. tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_desc b cap L) p /\
             tr_tensor_diagonal_grammar_cut_deck_flat p = c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB o CONJUNCT1 o
    REWRITE_RULE[tr_tensor_diagonal_knit_valid]) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`V:num->bool`; `f:num->R`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  EXISTS_TAC `tr_tensor_diagonal_multiset_tab (IMAGE (\v. tr_tensor_diagonal_grammar_cut_deck_part
                 (L:cut_deck) ((f:num->R) v)) V)
                (\i. tr_tensor_diagonal_multiset_tab {v | v IN V /\ tr_tensor_diagonal_grammar_cut_deck_part L (f v) = i} f)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET THEN ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_REALIZE THEN
    ASM_SMT_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_flat; TR_TENSOR_DIAGONAL_MULTISET_BIND_TAB;
    FINITE_IMAGE; FUN_EQ_THM; tr_tensor_diagonal_multiset_tab] THEN X_GEN_TAC `y:R` THEN
  MP_TAC(ISPECL [`\v. tr_tensor_diagonal_grammar_cut_deck_part (L:cut_deck) ((f:num->R) v)`;
                 `\v:num. 1`; `{v:num | v IN V /\ (f:num->R) v = y}`;
                 `IMAGE (\v. tr_tensor_diagonal_grammar_cut_deck_part (L:cut_deck) ((f:num->R) v)) V`]
    NSUM_GROUP) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN ANTS_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `i:I` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Presenting an assembly of descriptors.                                    *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_cut_deck_arity = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_arity b cap (L:cut_deck) (d:J->R->num) i =
    tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L (d i)`;;

let tr_tensor_diagonal_grammar_cut_deck_windows = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_windows b cap (L:cut_deck) (d:J->R->num) i =
    tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L (d i)`;;

let tr_tensor_diagonal_grammar_cut_deck_present = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_present b cap (L:cut_deck) (d:J->R->num)
     (v:J#num) =
    tr_tensor_diagonal_grammar_cut_deck_desc_row b cap L (d (FST v)) (SND v)`;;

let tr_tensor_diagonal_grammar_cut_deck_stubs = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_stubs b cap (L:cut_deck) (d:J->R->num)
     (z:J#num) =
    tr_tensor_diagonal_grammar_cut_deck_desc_edge b cap L (d (FST z)) (SND z)`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_TAB_PRESENT = prove
 (`!b cap (L:cut_deck) (Ix:J->bool) d.
     FINITE Ix /\ (!i. i IN Ix ==> d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L)
     ==> tr_tensor_diagonal_multiset_tab
           (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d))
           (tr_tensor_diagonal_grammar_cut_deck_present b cap L d) =
         tr_tensor_diagonal_grammar_cut_deck_flat (tr_tensor_diagonal_multiset_tab Ix d)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_window_vert; tr_tensor_diagonal_grammar_cut_deck_flat;
    TR_TENSOR_DIAGONAL_MULTISET_BIND_TAB; TR_TENSOR_DIAGONAL_MULTISET_TAB_SIGMA;
    tr_tensor_diagonal_grammar_cut_deck_windows; TR_TENSOR_DIAGONAL_GREP_DESC_FACTS;
      tr_tensor_diagonal_grammar_cut_deck_present; ETA_AX;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_TAB_ROW]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_TERMINAL_PRESENT = prove
 (`!b cap (L:cut_deck) (Ix:J->bool) d v.
     (!i. i IN Ix ==> d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L) /\
     v IN tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d)
     ==> tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_grammar_cut_deck_knit L)
           (tr_tensor_diagonal_grammar_cut_deck_present b cap L d v) =
         tr_tensor_diagonal_window_terminals (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d) v`,
  ASM_SMT_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA;
    tr_tensor_diagonal_grammar_cut_deck_windows; tr_tensor_diagonal_grammar_cut_deck_present;
    tr_tensor_diagonal_window_terminals; TR_TENSOR_DIAGONAL_GREP_DESC_FACTS]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CROSS = prove
 (`!b cap (L:cut_deck) (d:J->R->num) i p.
     d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L /\
     p IN tr_tensor_diagonal_dart (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d i))
     ==> (tr_tensor_diagonal_grammar_cut_deck_outer L
            (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L))
               (tr_tensor_diagonal_grammar_cut_deck_present b cap L d) (tr_tensor_diagonal_map_embed_dart i p)) <=>
          ?s. s < tr_tensor_diagonal_grammar_cut_deck_arity b cap L d i /\
              tr_tensor_diagonal_window_stub (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d i) s = p)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_LAYOUT_VALID;
    tr_tensor_diagonal_grammar_cut_deck_layout;
    tr_tensor_diagonal_grammar_cut_deck_windows; tr_tensor_diagonal_grammar_cut_deck_arity;
    tr_tensor_diagonal_grammar_cut_deck_desc_W; tr_tensor_diagonal_grammar_cut_deck_desc_k;
      tr_tensor_diagonal_on_ports;
    tr_tensor_diagonal_map_embed_dart; tr_tensor_diagonal_grammar_cut_deck_present;
      tr_tensor_diagonal_grammar_cut_deck_desc_row]);;

let TR_TENSOR_DIAGONAL_GREP_STUBS_EQ = prove
 (`!b cap (L:cut_deck) (d:J->R->num).
     tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L))
       (tr_tensor_diagonal_grammar_cut_deck_present b cap L d) o
     tr_tensor_diagonal_window_embed_stub (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d) =
     tr_tensor_diagonal_grammar_cut_deck_stubs b cap L d`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; tr_tensor_diagonal_window_embed_stub; tr_tensor_diagonal_map_embed_stub;
              tr_tensor_diagonal_map_embed_dart; tr_tensor_diagonal_on_ports;
              tr_tensor_diagonal_grammar_cut_deck_present; tr_tensor_diagonal_grammar_cut_deck_stubs;
              tr_tensor_diagonal_grammar_cut_deck_desc_edge; tr_tensor_diagonal_grammar_cut_deck_windows]);;

let TR_TENSOR_DIAGONAL_GREP_INSIDE_EQ = prove
 (`!b cap (L:cut_deck) (d:J->R->num) i.
     tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L))
       (tr_tensor_diagonal_grammar_cut_deck_present b cap L d) o tr_tensor_diagonal_map_embed_dart i =
     tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L))
       (tr_tensor_diagonal_grammar_cut_deck_desc_row b cap L (d i))`,
  REWRITE_TAC[FUN_EQ_THM; o_THM; tr_tensor_diagonal_map_embed_dart; tr_tensor_diagonal_on_ports;
              tr_tensor_diagonal_grammar_cut_deck_present]);;

let TR_TENSOR_DIAGONAL_GREP_WINDOWS = prove
 (`!b cap (L:cut_deck) (Ix:J->bool) d.
     (!i. i IN Ix ==> d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L)
     ==> !i. i IN Ix ==> tr_tensor_diagonal_window b (tr_tensor_diagonal_grammar_cut_deck_arity b cap L d i)
                           (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d i)`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_arity;
    tr_tensor_diagonal_grammar_cut_deck_windows;
    TR_TENSOR_DIAGONAL_GREP_DESC_FACTS]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_GLUE_MATCH = prove
 (`!b cap (L:cut_deck) (Ix:J->bool) d wir.
     (!i. i IN Ix ==> d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L) /\
     tr_tensor_diagonal_window_wiring Ix (tr_tensor_diagonal_grammar_cut_deck_arity b cap L d) wir /\
     tr_tensor_diagonal_fits (tr_tensor_diagonal_window_stubs Ix (tr_tensor_diagonal_grammar_cut_deck_arity b cap L d)) wir
       (tr_tensor_diagonal_grammar_cut_deck_stubs b cap L d)
     ==> tr_tensor_diagonal_map_match
           (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d))
           (tr_tensor_diagonal_window_glue (tr_tensor_diagonal_grammar_cut_deck_arity b cap L d)
              (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d) wir)
           (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L))
              (tr_tensor_diagonal_grammar_cut_deck_present b cap L d))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_WINDOW_MATCH_GLUE_IFF; TR_TENSOR_DIAGONAL_GREP_STUBS_EQ;
    TR_TENSOR_DIAGONAL_GREP_INSIDE_EQ; TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_LAYOUT_VALID;
      tr_tensor_diagonal_grammar_cut_deck_layout;
    tr_tensor_diagonal_grammar_cut_deck_arity; tr_tensor_diagonal_grammar_cut_deck_windows;
      tr_tensor_diagonal_grammar_cut_deck_desc_k;
    tr_tensor_diagonal_grammar_cut_deck_desc_W; tr_tensor_diagonal_grammar_cut_deck_desc_row]);;

let TR_TENSOR_DIAGONAL_GREP_FINITE_VERT = prove
 (`!b cap (L:cut_deck) (Ix:J->bool) d.
     FINITE Ix /\ (!i. i IN Ix ==> d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L)
     ==> FINITE (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d))`,
  ASM_SMT_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_GPROJ_FINITE_SIGMA;
    tr_tensor_diagonal_grammar_cut_deck_windows; TR_TENSOR_DIAGONAL_GREP_DESC_FACTS]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_BAL_FLAT = prove
 (`!b rate cap (L:cut_deck) (Ix:J->bool) d.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ FINITE Ix /\
     (!i. i IN Ix ==> d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L)
     ==> (tr_tensor_diagonal_bal (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L))
            (tr_tensor_diagonal_grammar_cut_deck_flat (tr_tensor_diagonal_multiset_tab Ix d)) <=>
          tr_tensor_diagonal_in_bal
            (tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_window_stubs Ix (tr_tensor_diagonal_grammar_cut_deck_arity b cap L d))
               (tr_tensor_diagonal_grammar_cut_deck_stubs b cap L d)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_TAB_PRESENT] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_FINITE_VERT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_WINDOWS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EQ_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_bal; TR_TENSOR_DIAGONAL_SOCKETS_TAB] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM TR_TENSOR_DIAGONAL_GREP_STUBS_EQ] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_WINDOW_IN_BAL_BOUNDARY THEN
    MAP_EVERY EXISTS_TAC [`b:num`; `tr_tensor_diagonal_grammar_cut_deck_outer (L:cut_deck)`] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_outer; tr_tensor_diagonal_swap;
      TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CROSS];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_IN_BAL_TAB; TR_TENSOR_DIAGONAL_GZIP_CARD_STUBS;
      TR_TENSOR_DIAGONAL_BAL_TAB; tr_tensor_diagonal_window_wiring;
      TR_TENSOR_DIAGONAL_WINDOW_GLUE_MAP; TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_GLUE_MATCH;
      tr_tensor_diagonal_fits]]);;

let TR_TENSOR_DIAGONAL_GREP_PRESENT_VALID = prove
 (`!b rate cap (L:cut_deck) x (Ix:J->bool) d.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ FINITE Ix /\
     (!i. i IN Ix ==> d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L) /\
     tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_grammar_cut_deck_knit L) x
       (tr_tensor_diagonal_grammar_cut_deck_flat (tr_tensor_diagonal_multiset_tab Ix d))
     ==> ?G. tr_tensor_diagonal_map (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d)) G /\
             tr_tensor_diagonal_map_match (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d)) G
               (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L))
                  (tr_tensor_diagonal_grammar_cut_deck_present b cap L d)) /\
             (!u v. u IN tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d) /\
                    v IN tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d) /\
                    tr_tensor_diagonal_grammar_cut_deck_name L (tr_tensor_diagonal_grammar_cut_deck_present b cap L d u) =
                    tr_tensor_diagonal_grammar_cut_deck_name L (tr_tensor_diagonal_grammar_cut_deck_present b cap L d v)
                    ==> u = v) /\
             tr_tensor_diagonal_cut (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d)) G
               (\v. tr_tensor_diagonal_grammar_cut_deck_name L (tr_tensor_diagonal_grammar_cut_deck_present b cap L d v))
               (\v. tr_tensor_diagonal_grammar_cut_deck_part L (tr_tensor_diagonal_grammar_cut_deck_present b cap L d v)) rate cap`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_FINITE_VERT; TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_TAB_PRESENT;
    TR_TENSOR_DIAGONAL_KNIT_VALID_EXISTS_MATCH;
      TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_GUARANTEE_ANY]);;

let TR_TENSOR_DIAGONAL_GREP_LEADER = prove
 (`!b cap (L:cut_deck) (Ix:J->bool) d i.
     i IN Ix /\ d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L
     ==> ?u. (i,u) IN tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d) /\
             tr_tensor_diagonal_grammar_cut_deck_name L (tr_tensor_diagonal_grammar_cut_deck_present b cap L d (i,u)) =
             tr_tensor_diagonal_grammar_cut_deck_layout_id (tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap L (d i))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_LAYOUT_VALID) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_layout; tr_tensor_diagonal_window_vert;
    TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA; tr_tensor_diagonal_grammar_cut_deck_windows;
    tr_tensor_diagonal_grammar_cut_deck_present; tr_tensor_diagonal_grammar_cut_deck_desc_W;
    tr_tensor_diagonal_grammar_cut_deck_desc_row]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_ID_INJECTIVE = prove
 (`!b rate cap (L:cut_deck) x (Ix:J->bool) d i j.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ FINITE Ix /\
     (!i. i IN Ix ==> d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L) /\
     tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_grammar_cut_deck_knit L) x
       (tr_tensor_diagonal_grammar_cut_deck_flat (tr_tensor_diagonal_multiset_tab Ix d)) /\
     i IN Ix /\ j IN Ix /\
     tr_tensor_diagonal_grammar_cut_deck_layout_id (tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap L (d i)) =
     tr_tensor_diagonal_grammar_cut_deck_layout_id (tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap L (d j))
     ==> i = j`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_PRESENT_VALID; TR_TENSOR_DIAGONAL_GREP_LEADER]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_INJECTIVE = prove
 (`!b rate cap (L:cut_deck) x (Ix:J->bool) d i j.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ FINITE Ix /\
     (!i. i IN Ix ==> d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L) /\
     tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_grammar_cut_deck_knit L) x
       (tr_tensor_diagonal_grammar_cut_deck_flat (tr_tensor_diagonal_multiset_tab Ix d)) /\
     i IN Ix /\ j IN Ix /\ d i = d j
     ==> i = j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_ID_INJECTIVE THEN
  ASM_SMT_TAC[]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_NODUP = prove
 (`!b rate cap (L:cut_deck) x p.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_desc b cap L) p /\
     tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_grammar_cut_deck_knit L) x (tr_tensor_diagonal_grammar_cut_deck_flat p)
     ==> tr_tensor_diagonal_mnodup p`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB; TR_TENSOR_DIAGONAL_MULTISET_NODUP_TAB;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_INJECTIVE]);;

let TR_TENSOR_DIAGONAL_GREP_PART_PRESENT = prove
 (`!b cap (L:cut_deck) (Ix:J->bool) d v.
     (!i. i IN Ix ==> d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L) /\
     v IN tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d)
     ==> tr_tensor_diagonal_grammar_cut_deck_part L (tr_tensor_diagonal_grammar_cut_deck_present b cap L d v) =
         tr_tensor_diagonal_grammar_cut_deck_layout_id (tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap L (d (FST v)))`,
  ASM_SMT_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_LAYOUT_VALID;
    tr_tensor_diagonal_grammar_cut_deck_layout; tr_tensor_diagonal_grammar_cut_deck_windows;
      tr_tensor_diagonal_grammar_cut_deck_desc_W;
    tr_tensor_diagonal_grammar_cut_deck_present; tr_tensor_diagonal_grammar_cut_deck_desc_row]);;

let TR_TENSOR_DIAGONAL_GREP_FILTER_FLAT = prove
 (`!b rate cap (L:cut_deck) x (Ix:J->bool) d i.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ FINITE Ix /\
     (!i. i IN Ix ==> d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L) /\
     tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_grammar_cut_deck_knit L) x
       (tr_tensor_diagonal_grammar_cut_deck_flat (tr_tensor_diagonal_multiset_tab Ix d)) /\
     i IN Ix
     ==> tr_tensor_diagonal_mfilter
           (\r. tr_tensor_diagonal_grammar_cut_deck_part L r =
                tr_tensor_diagonal_grammar_cut_deck_layout_id (tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap L (d i)))
           (tr_tensor_diagonal_grammar_cut_deck_flat (tr_tensor_diagonal_multiset_tab Ix d)) = d i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_TAB_PRESENT; TR_TENSOR_DIAGONAL_MULTISET_FILTER_TAB] THEN
  SUBGOAL_THEN `(d:J->R->num) i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap (L:cut_deck)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_DESC_FACTS) THEN
  MP_TAC(ISPECL [`tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap (L:cut_deck) ((d:J->R->num) i))`;
                 `{v | v IN tr_tensor_diagonal_window_vert (Ix:J->bool) (tr_tensor_diagonal_grammar_cut_deck_windows b cap (L:cut_deck) (d:J->R->num)) /\
                       tr_tensor_diagonal_grammar_cut_deck_part L (tr_tensor_diagonal_grammar_cut_deck_present b cap L d v) =
                       tr_tensor_diagonal_grammar_cut_deck_layout_id (tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap L (d i))}`;
                 `\u:num. (i:J,u)`; `SND:J#num->num`;
                 `tr_tensor_diagonal_grammar_cut_deck_present b cap (L:cut_deck) (d:J->R->num)`]
    TR_TENSOR_DIAGONAL_MULTISET_TAB_REINDEX) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_equiv; tr_tensor_diagonal_window_vert;
      TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA; tr_tensor_diagonal_grammar_cut_deck_windows;
      TR_TENSOR_DIAGONAL_GREP_PART_PRESENT; TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_ID_INJECTIVE];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_present; ETA_AX;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_TAB_ROW]);;

let TR_TENSOR_DIAGONAL_GREP_MEM_FLAT = prove
 (`!b rate cap (L:cut_deck) x p r.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_desc b cap L) p /\
     tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_grammar_cut_deck_knit L) x (tr_tensor_diagonal_grammar_cut_deck_flat p) /\
     r IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L
     ==> (r IN tr_tensor_diagonal_msupp p <=>
          tr_tensor_diagonal_mfilter
            (\a. tr_tensor_diagonal_grammar_cut_deck_part L a =
                 tr_tensor_diagonal_grammar_cut_deck_layout_id (tr_tensor_diagonal_grammar_cut_deck_desc_layout b cap L r))
            (tr_tensor_diagonal_grammar_cut_deck_flat p) = r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MEM_TAB] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM))) THEN
    ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GREP_FILTER_FLAT];
    DISCH_TAC] THEN
  SUBGOAL_THEN `?a:R. ~(r a = 0)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`b:num`; `cap:num`; `L:cut_deck`; `r:R->num`]
      TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_SIZE_POS) THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `r:R->num = tr_tensor_diagonal_mempty` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[tr_tensor_diagonal_mempty; FUN_EQ_THM];
      REWRITE_TAC[TR_TENSOR_DIAGONAL_GZIP_MEMPTY; LT_REFL]];
    ALL_TAC] THEN
  UNDISCH_TAC `~((r:R->num) a = 0)` THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o RATOR_CONV) [SYM th]) THEN
  REWRITE_TAC[tr_tensor_diagonal_mfilter] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`b:num`; `cap:num`; `L:cut_deck`; `Ix:num->bool`; `f:num->R->num`]
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_TAB_PRESENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[GSYM th])) THEN
  SUBGOAL_THEN `(a:R) IN tr_tensor_diagonal_msupp
                  (tr_tensor_diagonal_multiset_tab
                    (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap (L:cut_deck) (f:num->R->num)))
                    (tr_tensor_diagonal_grammar_cut_deck_present b cap L f))` MP_TAC THENL
   [ASM_REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MEM_TAB; TR_TENSOR_DIAGONAL_GREP_FINITE_VERT] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num#num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`b:num`; `cap:num`; `L:cut_deck`; `Ix:num->bool`; `f:num->R->num`;
                 `v:num#num`] TR_TENSOR_DIAGONAL_GREP_PART_PRESENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  EXISTS_TAC `FST (v:num#num)` THEN
  SUBGOAL_THEN `FST (v:num#num) IN Ix` ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`b:num`; `rate:num`; `cap:num`; `L:cut_deck`; `x:num->bool`;
                 `Ix:num->bool`; `f:num->R->num`; `FST (v:num#num)`] TR_TENSOR_DIAGONAL_GREP_FILTER_FLAT) THEN
  ASM_SIMP_TAC[GSYM TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_TAB_PRESENT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_UNIQUE = prove
 (`!b rate cap (L:cut_deck) x p q.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_desc b cap L) p /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_desc b cap L) q /\
     tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_grammar_cut_deck_knit L) x (tr_tensor_diagonal_grammar_cut_deck_flat p) /\
     tr_tensor_diagonal_grammar_cut_deck_flat p = tr_tensor_diagonal_grammar_cut_deck_flat q
     ==> p = q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck)) x
                  (tr_tensor_diagonal_grammar_cut_deck_flat q)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_NODUP) THEN
  MP_TAC(ISPECL [`b:num`; `rate:num`; `cap:num`; `L:cut_deck`; `x:num->bool`; `q:(R->num)->num`]
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_NODUP) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_mnodup] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `r:R->num` THEN
  MATCH_MP_TAC(ARITH_RULE `p <= 1 /\ q <= 1 /\ (~(p = 0) <=> ~(q = 0)) ==> p = q`) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(r:R->num) IN tr_tensor_diagonal_grammar_cut_deck_desc b cap (L:cut_deck)` THENL
   [MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_MEM_FLAT) THEN
    MP_TAC(ISPECL [`b:num`; `rate:num`; `cap:num`; `L:cut_deck`; `x:num->bool`;
                   `q:(R->num)->num`; `r:R->num`] TR_TENSOR_DIAGONAL_GREP_MEM_FLAT) THEN
    ASM_REWRITE_TAC[tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN SMT_TAC[];
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_multiset" with _ -> false))) THEN
    REWRITE_TAC[tr_tensor_diagonal_multiset; SUBSET; tr_tensor_diagonal_msupp; IN_ELIM_THM] THEN
    ASM_SMT_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Exhibits.                                                                 *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_cut_deck_exhibit = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_exhibit b cap (L:cut_deck) (c:R->num)
     (Ix:J->bool) d wir <=>
    FINITE Ix /\ (!i. i IN Ix ==> d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L) /\
    tr_tensor_diagonal_grammar_cut_deck_flat (tr_tensor_diagonal_multiset_tab Ix d) = c /\
    tr_tensor_diagonal_window_wiring Ix (tr_tensor_diagonal_grammar_cut_deck_arity b cap L d) wir /\
    tr_tensor_diagonal_fits (tr_tensor_diagonal_window_stubs Ix (tr_tensor_diagonal_grammar_cut_deck_arity b cap L d)) wir
      (tr_tensor_diagonal_grammar_cut_deck_stubs b cap L d)`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT = prove
 (`!b rate cap (L:cut_deck) x c.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\
     c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit L) x
     ==> ?(Ix:num->bool) d wir. tr_tensor_diagonal_grammar_cut_deck_exhibit b cap L c Ix d wir`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_COVER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:(R->num)->num` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`Ix:num->bool`; `d:num->R->num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> is_eq(concl th) && rand(concl th) = `p:(R->num)->num`)) THEN
  MP_TAC(ISPECL [`b:num`; `rate:num`; `cap:num`; `L:cut_deck`; `Ix:num->bool`; `d:num->R->num`]
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_BAL_FLAT) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck)) x` THEN
  REWRITE_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM; tr_tensor_diagonal_knit_valid] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_IN_BAL_TAB; TR_TENSOR_DIAGONAL_GZIP_CARD_STUBS] THEN
  DISCH_THEN(X_CHOOSE_THEN `wir:num#num->num#num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`Ix:num->bool`; `d:num->R->num`; `wir:num#num->num#num`] THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_exhibit; tr_tensor_diagonal_window_wiring; tr_tensor_diagonal_fits]);;

let tr_tensor_diagonal_grammar_cut_deck_exhibit_disk = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_exhibit_disk b cap (L:cut_deck)
     (d:J->R->num) wir =
    tr_tensor_diagonal_window_glue (tr_tensor_diagonal_grammar_cut_deck_arity b cap L d)
      (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d) wir`;;

let tr_tensor_diagonal_grammar_cut_deck_exhibit_data = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_exhibit_data b cap (L:cut_deck)
     (Ix:J->bool) (d:J->R->num) wir l =
    tr_tensor_diagonal_window_boundary Ix (tr_tensor_diagonal_grammar_cut_deck_arity b cap L d) wir l`;;


let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_FACTS = prove
 (`!b rate cap (L:cut_deck) x c (Ix:J->bool) d wir.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\
     c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit L) x /\
     tr_tensor_diagonal_grammar_cut_deck_exhibit b cap L c Ix d wir
     ==> tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_grammar_cut_deck_knit L) x
           (tr_tensor_diagonal_grammar_cut_deck_flat (tr_tensor_diagonal_multiset_tab Ix d)) /\
         (!i j. i IN Ix /\ j IN Ix /\ d i = d j ==> i = j) /\
         tr_tensor_diagonal_multiset_tab
           (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d))
           (tr_tensor_diagonal_grammar_cut_deck_present b cap L d) = c /\
         (!p. tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_desc b cap L) p /\
              tr_tensor_diagonal_grammar_cut_deck_flat p = c
              ==> p = tr_tensor_diagonal_multiset_tab Ix d) /\
         tr_tensor_diagonal_map (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d))
           (tr_tensor_diagonal_grammar_cut_deck_exhibit_disk b cap L d wir) /\
         tr_tensor_diagonal_map_match
           (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d))
           (tr_tensor_diagonal_grammar_cut_deck_exhibit_disk b cap L d wir)
           (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L))
              (tr_tensor_diagonal_grammar_cut_deck_present b cap L d)) /\
         tr_tensor_diagonal_map_panel b
           (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d))
           (tr_tensor_diagonal_grammar_cut_deck_exhibit_disk b cap L d wir)
           (tr_tensor_diagonal_window_terminals (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d)) /\
         (!z z'. z IN tr_tensor_diagonal_window_stubs Ix (tr_tensor_diagonal_grammar_cut_deck_arity b cap L d) /\
                 z' IN tr_tensor_diagonal_window_stubs Ix (tr_tensor_diagonal_grammar_cut_deck_arity b cap L d) /\
                 tr_tensor_diagonal_grammar_cut_deck_stubs b cap L d z = tr_tensor_diagonal_grammar_cut_deck_stubs b cap L d z'
                 ==> z = z')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_exhibit; tr_tensor_diagonal_knit_cfg; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_CUT_KNIT) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_WINDOWS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_FINITE_VERT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_TAB_PRESENT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_map (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap
       (L:cut_deck) (d:J->R->num)))
      (tr_tensor_diagonal_grammar_cut_deck_exhibit_disk b cap L d wir) /\
    tr_tensor_diagonal_map_match
      (tr_tensor_diagonal_window_vert Ix (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d))
      (tr_tensor_diagonal_grammar_cut_deck_exhibit_disk b cap L d wir)
      (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L))
         (tr_tensor_diagonal_grammar_cut_deck_present b cap L d))`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_exhibit_disk;
      TR_TENSOR_DIAGONAL_WINDOW_GLUE_MAP; TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_GLUE_MATCH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck)`;
                 `x:num->bool`; `c:R->num`;
                 `tr_tensor_diagonal_window_vert (Ix:J->bool) (tr_tensor_diagonal_grammar_cut_deck_windows b cap
                    (L:cut_deck) (d:J->R->num))`;
                 `tr_tensor_diagonal_grammar_cut_deck_present b cap (L:cut_deck) (d:J->R->num)`;
                 `tr_tensor_diagonal_grammar_cut_deck_exhibit_disk b cap (L:cut_deck) (d:J->R->num) wir`]
    TR_TENSOR_DIAGONAL_KNIT_VALID_SOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_INJECTIVE];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_UNIQUE;
      TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GZIP_PANEL_CONG; o_THM;
      TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_TERMINAL_PRESENT];
    REWRITE_TAC[GSYM TR_TENSOR_DIAGONAL_GREP_STUBS_EQ; o_THM] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_WINDOW_EMBED_STUB_INJECTIVE;
      TR_TENSOR_DIAGONAL_GZIP_EMBED_STUB_IN]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_COUNTS = prove
 (`!b rate cap (L:cut_deck) x c (Ix:J->bool) d wir q.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\
     c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit L) x /\
     tr_tensor_diagonal_grammar_cut_deck_exhibit b cap L c Ix d wir
     ==> nsum Ix (\i. tr_tensor_diagonal_mcard (d i)) = tr_tensor_diagonal_mcard c /\
         CARD Ix <= tr_tensor_diagonal_mcard c /\
         nsum Ix (\i. tr_tensor_diagonal_knit_terms (tr_tensor_diagonal_grammar_cut_deck_knit L) (d i)) = b /\
         nsum Ix (\i. tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_grammar_cut_deck_knit L) q (d i)) =
         tr_tensor_diagonal_knit_mass (tr_tensor_diagonal_grammar_cut_deck_knit L) q c /\
         (\e. isum Ix (\i. tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_grammar_cut_deck_knit L) (d i) e)) =
         tr_tensor_diagonal_knit_cost (tr_tensor_diagonal_grammar_cut_deck_knit L) c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_exhibit; tr_tensor_diagonal_knit_cfg; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_CUT_KNIT) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_multiset (:R->num) (tr_tensor_diagonal_multiset_tab (Ix:J->bool) (d:J->R->num)) /\
    FINITE (tr_tensor_diagonal_msupp (tr_tensor_diagonal_multiset_tab Ix d)) /\
    (!y. y IN tr_tensor_diagonal_msupp (tr_tensor_diagonal_multiset_tab Ix d)
         ==> tr_tensor_diagonal_multiset (:R) y /\ FINITE (tr_tensor_diagonal_msupp y))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET; IN_UNIV;
      TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP; FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_DESC_FACTS;
      tr_tensor_diagonal_multiset];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_flat; TR_TENSOR_DIAGONAL_GZIP_MCARD_MBIND;
    TR_TENSOR_DIAGONAL_KNIT_MASS_BIND; TR_TENSOR_DIAGONAL_KNIT_COST_BIND;
      TR_TENSOR_DIAGONAL_KNIT_TERMS_BIND;
    TR_TENSOR_DIAGONAL_MULTISET_NSUM_TAB; TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB; CARD_EQ_NSUM;
      NSUM_LE;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_SIZE_POS; TR_TENSOR_DIAGONAL_KNIT_VALID_TERMS]);;

let TR_TENSOR_DIAGONAL_GREP_BIJ_CARD = prove
 (`!(f:A->B) s t. BIJ f s t /\ FINITE s ==> FINITE t /\ CARD t = CARD s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `t = IMAGE (f:A->B) s` SUBST1_TAC THENL
   [ASM SET_TAC[]; ASM_SIMP_TAC[FINITE_IMAGE] THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_MESON_TAC[]]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_BOUND = prove
 (`!b rate cap (L:cut_deck) x c (Ix:J->bool) d wir.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\
     c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit L) x /\
     tr_tensor_diagonal_grammar_cut_deck_exhibit b cap L c Ix d wir
     ==> rate * nsum Ix (tr_tensor_diagonal_grammar_cut_deck_arity b cap L d) <= tr_tensor_diagonal_mcard c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_grammar_cut_deck_exhibit] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_grammar_cut_deck_exhibit" with _ -> false)) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_FINITE_VERT) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_WINDOWS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_grammar_cut_deck_exhibit_disk]) THEN
  ABBREV_TAC `VV = tr_tensor_diagonal_window_vert (Ix:J->bool)
                     (tr_tensor_diagonal_grammar_cut_deck_windows b cap (L:cut_deck) (d:J->R->num))` THEN
  ABBREV_TAC `GG = tr_tensor_diagonal_window_glue
                     (tr_tensor_diagonal_grammar_cut_deck_arity b cap (L:cut_deck) (d:J->R->num))
                     (tr_tensor_diagonal_grammar_cut_deck_windows b cap L d) wir` THEN
  MP_TAC(ISPECL [`b:num`; `rate:num`; `cap:num`; `L:cut_deck`; `VV:(J#num)->bool`;
                 `x:num->bool`; `tr_tensor_diagonal_grammar_cut_deck_present b cap (L:cut_deck) (d:J->R->num)`;
                 `GG:(J#num)#num->(J#num)#num`] TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_GUARANTEE_ANY) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_cut] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
  ASM_SIMP_TAC[MULT_CLAUSES; ADD_CLAUSES; TR_TENSOR_DIAGONAL_MAP_PANEL_SPARSE] THEN
  SUBGOAL_THEN `CARD (VV:(J#num)->bool) = tr_tensor_diagonal_mcard (c:R->num)` SUBST1_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[] `(x:num) = y ==> rate * y <= n ==> rate * x <= n`) THEN
  MP_TAC(ISPECL [`b:num`; `Ix:J->bool`;
                 `tr_tensor_diagonal_grammar_cut_deck_arity b cap (L:cut_deck) (d:J->R->num)`;
                 `tr_tensor_diagonal_grammar_cut_deck_windows b cap (L:cut_deck) (d:J->R->num)`;
                 `\e:(J#num)#num. ~(tr_tensor_diagonal_grammar_cut_deck_part (L:cut_deck)
                                      (tr_tensor_diagonal_grammar_cut_deck_present b cap L (d:J->R->num) (FST e)) =
                                    tr_tensor_diagonal_grammar_cut_deck_part L
                                      (tr_tensor_diagonal_grammar_cut_deck_present b cap L d (FST ((GG:(J#num)#num->(J#num)#num) e))))`]
    TR_TENSOR_DIAGONAL_WINDOW_STUB_BIJECTIVE) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CROSS;
      TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_OUTER_IFF; tr_tensor_diagonal_window_vert;
      TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA; tr_tensor_diagonal_grammar_cut_deck_present;
      tr_tensor_diagonal_grammar_cut_deck_windows; TR_TENSOR_DIAGONAL_GREP_DESC_FACTS;
      TR_TENSOR_DIAGONAL_MAP_IN_DART; tr_tensor_diagonal_map_embed_dart];
    ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GZIP_CARD_STUBS; TR_TENSOR_DIAGONAL_GREP_BIJ_CARD;
    tr_tensor_diagonal_map_cross]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_DATA_CARD = prove
 (`!b cap (L:cut_deck) (Ix:J->bool) d wir l.
     FINITE Ix
     ==> FINITE (tr_tensor_diagonal_grammar_cut_deck_exhibit_data b cap L Ix d wir l) /\
         CARD (tr_tensor_diagonal_grammar_cut_deck_exhibit_data b cap L Ix d wir l) <=
         2 EXP (2 * l * nsum Ix (tr_tensor_diagonal_grammar_cut_deck_arity b cap L d))`,
  SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_exhibit_data; TR_TENSOR_DIAGONAL_WINDOW_BOUNDARY_CARD]);;

let tr_tensor_diagonal_grammar_cut_deck_desc_value = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_desc_value b cap (L:cut_deck) (d:R->num) =
    tr_tensor_diagonal_window_part (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L d)
      (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d)
      (\v. tr_tensor_diagonal_deck_rule (tr_tensor_diagonal_grammar_cut_deck_deck L)
             (tr_tensor_diagonal_grammar_cut_deck_desc_row b cap L d v))`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_WEIGHT = prove
 (`!b rate cap (L:cut_deck) x c (Ix:J->bool) d wir l.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\
     c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit L) x /\
     tr_tensor_diagonal_grammar_cut_deck_exhibit b cap L c Ix d wir /\
     (!r. r IN tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit L)
          ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_deck_rule (tr_tensor_diagonal_grammar_cut_deck_deck L) r) l)
     ==> tr_tensor_diagonal_deck_weight (tr_tensor_diagonal_grammar_cut_deck_deck L) x c =
         isum (tr_tensor_diagonal_grammar_cut_deck_exhibit_data b cap L Ix d wir l)
           (\y. iproduct Ix (\i. tr_tensor_diagonal_grammar_cut_deck_desc_value b cap L (d i)
                                   (tr_tensor_diagonal_window_boundary_get y i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_grammar_cut_deck_exhibit] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_grammar_cut_deck_exhibit" with _ -> false)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_CUT_KNIT) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_WINDOWS) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`b:num`; `Ix:J->bool`;
                 `tr_tensor_diagonal_grammar_cut_deck_arity b cap (L:cut_deck) (d:J->R->num)`;
                 `tr_tensor_diagonal_grammar_cut_deck_windows b cap (L:cut_deck) (d:J->R->num)`;
                 `wir:J#num->J#num`; `tr_tensor_diagonal_grammar_cut_deck_deck (L:cut_deck)`;
                 `x:num->bool`; `c:R->num`;
                 `tr_tensor_diagonal_grammar_cut_deck_present b cap (L:cut_deck) (d:J->R->num)`;
                 `l:num`] TR_TENSOR_DIAGONAL_WINDOW_DECK_FACTOR) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_grammar_cut_deck_exhibit_disk; tr_tensor_diagonal_grammar_cut_deck_knit]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA;
     tr_tensor_diagonal_grammar_cut_deck_present;
     tr_tensor_diagonal_grammar_cut_deck_windows; TR_TENSOR_DIAGONAL_GREP_DESC_FACTS;
     tr_tensor_diagonal_grammar_cut_deck_knit];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_exhibit_data; tr_tensor_diagonal_grammar_cut_deck_desc_value;
              tr_tensor_diagonal_grammar_cut_deck_arity; tr_tensor_diagonal_grammar_cut_deck_windows;
              tr_tensor_diagonal_grammar_cut_deck_present]);;

(* ------------------------------------------------------------------------- *)
(* Alternatives and catalogs.                                                *)
(* ------------------------------------------------------------------------- *)

let tr_tensor_diagonal_grammar_cut_deck_alt_INDUCT,tr_tensor_diagonal_grammar_cut_deck_alt_RECURSION = define_type
 "tr_tensor_diagonal_grammar_cut_deck_alt =
    tr_tensor_diagonal_grammar_cut_deck_mk_alt ((num)tr_tensor_diagonal_window) (num->bool) (num->num)
      (num->(T)tr_tensor_diagonal_local_rule) int";;

let tr_tensor_diagonal_grammar_cut_deck_alt_W = define
 `tr_tensor_diagonal_grammar_cut_deck_alt_W
    (tr_tensor_diagonal_grammar_cut_deck_mk_alt W bt ht (rl:num->(T)tr_tensor_diagonal_local_rule) e) = W`;;

let tr_tensor_diagonal_grammar_cut_deck_alt_bit = define
 `tr_tensor_diagonal_grammar_cut_deck_alt_bit
    (tr_tensor_diagonal_grammar_cut_deck_mk_alt W bt ht (rl:num->(T)tr_tensor_diagonal_local_rule) e) = bt`;;

let tr_tensor_diagonal_grammar_cut_deck_alt_heat = define
 `tr_tensor_diagonal_grammar_cut_deck_alt_heat
    (tr_tensor_diagonal_grammar_cut_deck_mk_alt W bt ht (rl:num->(T)tr_tensor_diagonal_local_rule) e) = ht`;;

let tr_tensor_diagonal_grammar_cut_deck_alt_rule = define
 `tr_tensor_diagonal_grammar_cut_deck_alt_rule
    (tr_tensor_diagonal_grammar_cut_deck_mk_alt W bt ht (rl:num->(T)tr_tensor_diagonal_local_rule) e) = rl`;;

let tr_tensor_diagonal_grammar_cut_deck_alt_e = define
 `tr_tensor_diagonal_grammar_cut_deck_alt_e
    (tr_tensor_diagonal_grammar_cut_deck_mk_alt W bt ht (rl:num->(T)tr_tensor_diagonal_local_rule) e) = e`;;

let tr_tensor_diagonal_grammar_cut_deck_alt = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_alt b cap (L:cut_deck) (d:R->num)
     (a:(T)tr_tensor_diagonal_grammar_cut_deck_alt) <=>
    tr_tensor_diagonal_window b (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L d)
      (tr_tensor_diagonal_grammar_cut_deck_alt_W a) /\
    tr_tensor_diagonal_window_subs (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L d)
      (tr_tensor_diagonal_grammar_cut_deck_desc_W b cap L d) (tr_tensor_diagonal_grammar_cut_deck_alt_W a) /\
    tr_tensor_diagonal_observations (tr_tensor_diagonal_window_terminal (tr_tensor_diagonal_grammar_cut_deck_alt_W a))
      (tr_tensor_diagonal_grammar_cut_deck_alt_bit a)
      (tr_tensor_diagonal_multiset_tab (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_alt_W a)) (\v. v)) =
    tr_tensor_diagonal_knit_obs (tr_tensor_diagonal_grammar_cut_deck_knit L) d /\
    (!v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_alt_W a)
         ==> tr_tensor_diagonal_local_rule (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v)) /\
    (!v s. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_alt_W a) /\
           s IN tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v)
           ==> abs (tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v) s) <= &1)`;;

let tr_tensor_diagonal_grammar_cut_deck_alt_size = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_alt_size (a:(T)tr_tensor_diagonal_grammar_cut_deck_alt) =
    CARD (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_alt_W a))`;;

let tr_tensor_diagonal_grammar_cut_deck_alt_mass = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_alt_mass (a:(T)tr_tensor_diagonal_grammar_cut_deck_alt) q =
    nsum (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_alt_W a))
      (\v. q EXP tr_tensor_diagonal_grammar_cut_deck_alt_heat a v)`;;

let tr_tensor_diagonal_grammar_cut_deck_alt_value = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_alt_value b cap (L:cut_deck) (d:R->num)
     (a:(T)tr_tensor_diagonal_grammar_cut_deck_alt) =
    tr_tensor_diagonal_window_part (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L d)
      (tr_tensor_diagonal_grammar_cut_deck_alt_W a) (tr_tensor_diagonal_grammar_cut_deck_alt_rule a)`;;

let TR_TENSOR_DIAGONAL_GREP_MATCHED_CONG = prove
 (`!(V:A->bool) G (Ix:I->bool) leg x m m'.
     tr_tensor_diagonal_map V G /\ (!i. i IN Ix ==> leg i IN tr_tensor_diagonal_dart V) /\
     (!d. d IN tr_tensor_diagonal_dart V ==> m d = m' d)
     ==> (tr_tensor_diagonal_map_matched V G Ix leg x m <=> tr_tensor_diagonal_map_matched V G Ix leg x m')`,
  ASM_SMT_TAC[tr_tensor_diagonal_map_matched; tr_tensor_diagonal_map]);;

let TR_TENSOR_DIAGONAL_GREP_PARTITION_RECODE = prove
 (`!(V:A->bool) G (r:A->(S)tr_tensor_diagonal_local_rule) (r':A->(T)tr_tensor_diagonal_local_rule)
    (Ix:I->bool) leg x (ds:A->T->S).
     tr_tensor_diagonal_map V G /\ (!i. i IN Ix ==> leg i IN tr_tensor_diagonal_dart V) /\
     (!v. v IN V
          ==> BIJ (ds v) (tr_tensor_diagonal_local_rule_state (r' v)) (tr_tensor_diagonal_local_rule_state (r v)) /\
              (!t p. t IN tr_tensor_diagonal_local_rule_state (r' v)
                     ==> tr_tensor_diagonal_local_rule_msg (r' v) t p = tr_tensor_diagonal_local_rule_msg (r v) (ds v t) p) /\
              (!t. t IN tr_tensor_diagonal_local_rule_state (r' v)
                   ==> tr_tensor_diagonal_local_rule_wt (r' v) t = tr_tensor_diagonal_local_rule_wt (r v) (ds v t)))
     ==> tr_tensor_diagonal_map_partition V G r' Ix leg x = tr_tensor_diagonal_map_partition V G r Ix leg x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[TR_TENSOR_DIAGONAL_MAP_PARTITION_EQ] THEN
  MP_TAC(ISPECL [`V:A->bool`; `\v:A. tr_tensor_diagonal_local_rule_state ((r':A->(T)tr_tensor_diagonal_local_rule) v)`;
                 `\v:A. tr_tensor_diagonal_local_rule_state ((r:A->(S)tr_tensor_diagonal_local_rule) v)`;
                 `ds:A->T->S`] TR_TENSOR_DIAGONAL_GPROJ_CP_BIJ) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP TR_TENSOR_DIAGONAL_GPROJ_ISUM_BIJ th]) THEN
  MATCH_MP_TAC ISUM_EQ THEN X_GEN_TAC `t:A->T` THEN REWRITE_TAC[IN_CARTESIAN_PRODUCT] THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[] `(a <=> a') /\ (x:int) = x' ==> (if a then x else y) = (if a' then x' else
    y)`) THEN
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_MATCHED_CONG; TR_TENSOR_DIAGONAL_MAP_IN_DART;
    tr_tensor_diagonal_local_rule_messages; RESTRICTION; IPRODUCT_EQ]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_ALT_RESTATE = prove
 (`!b cap (L:cut_deck) d (a:(T)tr_tensor_diagonal_grammar_cut_deck_alt).
     tr_tensor_diagonal_grammar_cut_deck_alt b cap L d a
     ==> ?a':(num)tr_tensor_diagonal_grammar_cut_deck_alt.
           tr_tensor_diagonal_grammar_cut_deck_alt b cap L d a' /\
           tr_tensor_diagonal_grammar_cut_deck_alt_W a' = tr_tensor_diagonal_grammar_cut_deck_alt_W a /\
           tr_tensor_diagonal_grammar_cut_deck_alt_bit a' = tr_tensor_diagonal_grammar_cut_deck_alt_bit a /\
           tr_tensor_diagonal_grammar_cut_deck_alt_heat a' = tr_tensor_diagonal_grammar_cut_deck_alt_heat a /\
           tr_tensor_diagonal_grammar_cut_deck_alt_e a' = tr_tensor_diagonal_grammar_cut_deck_alt_e a /\
           tr_tensor_diagonal_grammar_cut_deck_alt_value b cap L d a' =
           tr_tensor_diagonal_grammar_cut_deck_alt_value b cap L d a /\
           (!v l. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_alt_W a) /\
                  tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v) l
                  ==> tr_tensor_diagonal_local_rule_small (tr_tensor_diagonal_grammar_cut_deck_alt_rule a' v) l) /\
           (!v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_alt_W a)
                ==> CARD (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_grammar_cut_deck_alt_rule a' v)) =
                    CARD (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_grammar_cut_deck_alt]) THEN
  SUBGOAL_THEN
   `?(es:num->T->num) (ds:num->num->T). !v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_alt_W (a:(T)tr_tensor_diagonal_grammar_cut_deck_alt))
       ==> (!s. s IN tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v)
                ==> es v s IN {i | i < CARD (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v))} /\
                    ds v (es v s) = s) /\
           (!i. i IN {i | i < CARD (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v))}
                ==> ds v i IN tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v) /\
                    es v (ds v i) = i)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM SKOLEM_THM; RIGHT_EXISTS_IMP_THM] THEN ASM_SMT_TAC[CARD_EQ_BIJECTIONS;
     FINITE_NUMSEG_LT; CARD_NUMSEG_LT; tr_tensor_diagonal_local_rule];
    ALL_TAC] THEN
  EXISTS_TAC
   `tr_tensor_diagonal_grammar_cut_deck_mk_alt (tr_tensor_diagonal_grammar_cut_deck_alt_W (a:(T)tr_tensor_diagonal_grammar_cut_deck_alt))
      (tr_tensor_diagonal_grammar_cut_deck_alt_bit a) (tr_tensor_diagonal_grammar_cut_deck_alt_heat a)
      (\v. tr_tensor_diagonal_mk_local_rule
             {i | i < CARD (tr_tensor_diagonal_local_rule_state (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v))}
             (\t p. tr_tensor_diagonal_local_rule_msg (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v) ((ds:num->num->T) v t) p)
             (\t. tr_tensor_diagonal_local_rule_wt (tr_tensor_diagonal_grammar_cut_deck_alt_rule a v) (ds v t)))
      (tr_tensor_diagonal_grammar_cut_deck_alt_e a)` THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_alt_W;
    tr_tensor_diagonal_grammar_cut_deck_alt_bit; tr_tensor_diagonal_grammar_cut_deck_alt_heat;
    tr_tensor_diagonal_grammar_cut_deck_alt_rule; tr_tensor_diagonal_grammar_cut_deck_alt_e;
    tr_tensor_diagonal_local_rule_state; CARD_NUMSEG_LT] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_alt; tr_tensor_diagonal_grammar_cut_deck_alt_W;
      tr_tensor_diagonal_grammar_cut_deck_alt_bit; tr_tensor_diagonal_grammar_cut_deck_alt_rule;
      tr_tensor_diagonal_local_rule_state; tr_tensor_diagonal_local_rule_wt;
      tr_tensor_diagonal_local_rule; FINITE_NUMSEG_LT];
    REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_grammar_cut_deck_alt_value; tr_tensor_diagonal_window_part;
                tr_tensor_diagonal_grammar_cut_deck_alt_W; tr_tensor_diagonal_grammar_cut_deck_alt_rule] THEN
    X_GEN_TAC `y:num->num#num` THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GREP_PARTITION_RECODE THEN
    EXISTS_TAC `ds:num->num->T` THEN
    REWRITE_TAC[tr_tensor_diagonal_local_rule_state; tr_tensor_diagonal_local_rule_msg;
                tr_tensor_diagonal_local_rule_wt; IN_ELIM_THM] THEN
    UNDISCH_TAC `tr_tensor_diagonal_window b (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap (L:cut_deck) d)
      (tr_tensor_diagonal_grammar_cut_deck_alt_W (a:(T)tr_tensor_diagonal_grammar_cut_deck_alt))` THEN
    REWRITE_TAC[tr_tensor_diagonal_window] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `v:num` THEN DISCH_TAC THEN REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM] THEN
    ASM_SMT_TAC[];
    ASM_SIMP_TAC[tr_tensor_diagonal_local_rule_small; tr_tensor_diagonal_local_rule_state;
      tr_tensor_diagonal_local_rule_msg; tr_tensor_diagonal_local_rule_wt; FINITE_NUMSEG_LT;
      CARD_NUMSEG_LT]]);;

let tr_tensor_diagonal_grammar_cut_deck_catalog_INDUCT,tr_tensor_diagonal_grammar_cut_deck_catalog_RECURSION =
  define_type
 "tr_tensor_diagonal_grammar_cut_deck_catalog =
    tr_tensor_diagonal_grammar_cut_deck_mk_catalog ((R->num)->num)
      ((R->num)->num->(T)tr_tensor_diagonal_grammar_cut_deck_alt) ((R->num)->num->E->int)";;

let tr_tensor_diagonal_grammar_cut_deck_catalog_count = define
 `tr_tensor_diagonal_grammar_cut_deck_catalog_count
    (tr_tensor_diagonal_grammar_cut_deck_mk_catalog (ct:(R->num)->num)
       (al:(R->num)->num->(T)tr_tensor_diagonal_grammar_cut_deck_alt) (ch:(R->num)->num->E->int)) = ct`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog_alt = define
 `tr_tensor_diagonal_grammar_cut_deck_catalog_alt
    (tr_tensor_diagonal_grammar_cut_deck_mk_catalog (ct:(R->num)->num)
       (al:(R->num)->num->(T)tr_tensor_diagonal_grammar_cut_deck_alt) (ch:(R->num)->num->E->int)) = al`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog_charge = define
 `tr_tensor_diagonal_grammar_cut_deck_catalog_charge
    (tr_tensor_diagonal_grammar_cut_deck_mk_catalog (ct:(R->num)->num)
       (al:(R->num)->num->(T)tr_tensor_diagonal_grammar_cut_deck_alt) (ch:(R->num)->num->E->int)) = ch`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog b cap (L:cut_deck)
     (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) <=>
    !d j. d IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L /\
          j < tr_tensor_diagonal_grammar_cut_deck_catalog_count C d
          ==> tr_tensor_diagonal_grammar_cut_deck_alt b cap L d (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C d j)`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog_J = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_J (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) d =
    {j:num | j < tr_tensor_diagonal_grammar_cut_deck_catalog_count C d}`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog_Tag = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap (L:cut_deck)
     (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) =
    tr_tensor_diagonal_sigma (tr_tensor_diagonal_grammar_cut_deck_desc b cap L)
      (tr_tensor_diagonal_grammar_cut_deck_catalog_J C)`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog_win = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_win (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
     (t:(R->num)#num) =
    tr_tensor_diagonal_grammar_cut_deck_alt_W (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (FST t) (SND t))`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog_edge = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_edge b cap (L:cut_deck)
     (t:(R->num)#num) =
    tr_tensor_diagonal_grammar_cut_deck_desc_edge b cap L (FST t)`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog_R = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_R b cap (L:cut_deck)
     (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) =
    tr_tensor_diagonal_window_vert (tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C)
      (tr_tensor_diagonal_grammar_cut_deck_catalog_win C)`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog_bit = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_bit (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
     (r:((R->num)#num)#num) =
    tr_tensor_diagonal_grammar_cut_deck_alt_bit
      (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (FST (FST r)) (SND (FST r))) (SND r)`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog_terminal = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_terminal (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
     (r:((R->num)#num)#num) =
    tr_tensor_diagonal_window_terminal (tr_tensor_diagonal_grammar_cut_deck_catalog_win C (FST r)) (SND r)`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog_sock = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_sock b cap (L:cut_deck)
     (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) =
    tr_tensor_diagonal_grammar_zipper_sock (\t:(R->num)#num. tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L (FST t))
      (tr_tensor_diagonal_grammar_cut_deck_catalog_win C) (tr_tensor_diagonal_grammar_cut_deck_catalog_edge b cap L)`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog_before = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_before (p:(R->num)#num->num) =
    tr_tensor_diagonal_grammar_cut_deck_flat (tr_tensor_diagonal_mmap FST p)`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog_after = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_after (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
     (p:(R->num)#num->num) =
    tr_tensor_diagonal_mbind p (tr_tensor_diagonal_grammar_zipper_rows (tr_tensor_diagonal_grammar_cut_deck_catalog_win C))`;;

let TR_TENSOR_DIAGONAL_GREP_ARITY_FST = prove
 (`!b cap (L:cut_deck) (f:J->(R->num)#num).
     tr_tensor_diagonal_grammar_cut_deck_arity b cap L (\i. FST (f i)) =
     (\i. tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L (FST (f i))) /\
     tr_tensor_diagonal_grammar_cut_deck_stubs b cap L (\i. FST (f i)) =
     tr_tensor_diagonal_grammar_zipper_stubs (tr_tensor_diagonal_grammar_cut_deck_catalog_edge b cap L) f`,
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_grammar_cut_deck_arity; tr_tensor_diagonal_grammar_cut_deck_stubs;
              tr_tensor_diagonal_grammar_zipper_stubs; tr_tensor_diagonal_grammar_cut_deck_catalog_edge]);;

let TR_TENSOR_DIAGONAL_GREP_TAG_ALT = prove
 (`!b cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) t.
     tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     t IN tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C
     ==> FST t IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L /\
         SND t < tr_tensor_diagonal_grammar_cut_deck_catalog_count C (FST t) /\
         tr_tensor_diagonal_grammar_cut_deck_alt b cap L (FST t)
           (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (FST t) (SND t)) /\
         tr_tensor_diagonal_window b (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L (FST t))
           (tr_tensor_diagonal_grammar_cut_deck_catalog_win C t)`,
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog;
    tr_tensor_diagonal_grammar_cut_deck_catalog_Tag; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA;
    tr_tensor_diagonal_grammar_cut_deck_catalog_J; IN_ELIM_THM;
    tr_tensor_diagonal_grammar_cut_deck_catalog_win; tr_tensor_diagonal_grammar_cut_deck_alt]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_BAL_AFTER = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) p.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C) p
     ==> (tr_tensor_diagonal_bal (tr_tensor_diagonal_grammar_cut_deck_catalog_sock b cap L C)
            (tr_tensor_diagonal_grammar_cut_deck_catalog_after C p) <=>
          tr_tensor_diagonal_bal (tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_grammar_cut_deck_knit L))
            (tr_tensor_diagonal_grammar_cut_deck_catalog_before p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `!i. i IN Ix ==>
      FST ((f:num->(R->num)#num) i) IN tr_tensor_diagonal_grammar_cut_deck_desc b cap (L:cut_deck) /\
      SND (f i) < tr_tensor_diagonal_grammar_cut_deck_catalog_count (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) (FST (f i)) /\
      tr_tensor_diagonal_grammar_cut_deck_alt b cap L (FST (f i))
        (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (FST (f i)) (SND (f i))) /\
      tr_tensor_diagonal_window b (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L (FST (f i)))
        (tr_tensor_diagonal_grammar_cut_deck_catalog_win C (f i))`
  (LABEL_TAC "tag") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GREP_TAG_ALT THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_after;
    tr_tensor_diagonal_grammar_cut_deck_catalog_before;
    tr_tensor_diagonal_grammar_cut_deck_catalog_sock; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB] THEN
  MP_TAC(ISPECL [`b:num`; `rate:num`; `cap:num`; `L:cut_deck`; `Ix:num->bool`;
                 `\i. FST ((f:num->(R->num)#num) i)`] TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_BAL_FLAT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`b:num`; `Ix:num->bool`;
                 `\t:(R->num)#num. tr_tensor_diagonal_grammar_cut_deck_desc_k b cap (L:cut_deck) (FST t)`;
                 `tr_tensor_diagonal_grammar_cut_deck_catalog_win (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)`;
                 `tr_tensor_diagonal_grammar_cut_deck_catalog_edge b cap (L:cut_deck)`;
                 `f:num->(R->num)#num`] TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_BALANCED) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[TR_TENSOR_DIAGONAL_GREP_ARITY_FST]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_OBS_AFTER = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) p.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C) p
     ==> tr_tensor_diagonal_observations (tr_tensor_diagonal_grammar_cut_deck_catalog_terminal C)
           (tr_tensor_diagonal_grammar_cut_deck_catalog_bit C) (tr_tensor_diagonal_grammar_cut_deck_catalog_after C p) =
         tr_tensor_diagonal_knit_obs (tr_tensor_diagonal_grammar_cut_deck_knit L)
           (tr_tensor_diagonal_grammar_cut_deck_catalog_before p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_after;
    tr_tensor_diagonal_grammar_cut_deck_catalog_before; tr_tensor_diagonal_grammar_cut_deck_flat;
    tr_tensor_diagonal_knit_obs; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB] THEN
  SUBGOAL_THEN `!i. i IN Ix ==>
      FST ((f:num->(R->num)#num) i) IN tr_tensor_diagonal_grammar_cut_deck_desc b cap (L:cut_deck) /\
      SND (f i) < tr_tensor_diagonal_grammar_cut_deck_catalog_count (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) (FST (f i)) /\
      tr_tensor_diagonal_grammar_cut_deck_alt b cap L (FST (f i))
        (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (FST (f i)) (SND (f i))) /\
      tr_tensor_diagonal_window b (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L (FST (f i)))
        (tr_tensor_diagonal_grammar_cut_deck_catalog_win C (f i))`
  (LABEL_TAC "tag") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GREP_TAG_ALT THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_DIAGONAL_OBSERVATIONS_BIND o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET; TR_TENSOR_DIAGONAL_MULTISET_MEM_TAB;
     tr_tensor_diagonal_grammar_zipper_rows; tr_tensor_diagonal_window];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) TR_TENSOR_DIAGONAL_OBSERVATIONS_BIND o rand o snd) THEN
  ANTS_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET; TR_TENSOR_DIAGONAL_MULTISET_MEM_TAB;
     TR_TENSOR_DIAGONAL_GREP_DESC_FACTS; tr_tensor_diagonal_multiset];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_BIND_TAB; FUN_EQ_THM] THEN X_GEN_TAC `y:num#bool` THEN
  MATCH_MP_TAC NSUM_EQ THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_THM_TAC THEN
  USE_THEN "tag" (MP_TAC o C MATCH_MP (ASSUME `(i:num) IN Ix`)) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[tr_tensor_diagonal_grammar_cut_deck_alt]) THEN
  DISCH_THEN(SUBST1_TAC o SYM o REWRITE_RULE[tr_tensor_diagonal_knit_obs]) THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_zipper_rows] THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_catalog_win
                  (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) ((f:num->(R->num)#num) i)))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_window" with _ -> false)) THEN
    SIMP_TAC[tr_tensor_diagonal_window];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [MATCH_MP TR_TENSOR_DIAGONAL_OBSERVATIONS_TAB th]) THEN
  REWRITE_TAC[o_DEF; tr_tensor_diagonal_grammar_cut_deck_catalog_terminal; tr_tensor_diagonal_grammar_cut_deck_catalog_bit;
              tr_tensor_diagonal_grammar_cut_deck_catalog_win; ETA_AX]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_PACK_AFTER = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) p.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C) p
     ==> tr_tensor_diagonal_grammar_zipper_pack (tr_tensor_diagonal_grammar_cut_deck_catalog_win C)
           (tr_tensor_diagonal_grammar_cut_deck_catalog_after C p) = p`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_after;
    TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_PACK_FLAT; TR_TENSOR_DIAGONAL_GREP_TAG_ALT;
    tr_tensor_diagonal_window]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_AFTER_PACK = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) m.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_catalog_R b cap L C) m /\
     tr_tensor_diagonal_bal (tr_tensor_diagonal_grammar_cut_deck_catalog_sock b cap L C) m
     ==> tr_tensor_diagonal_grammar_cut_deck_catalog_after C
           (tr_tensor_diagonal_grammar_zipper_pack (tr_tensor_diagonal_grammar_cut_deck_catalog_win C) m) = m`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_after;
    TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_FLAT_PACK; tr_tensor_diagonal_grammar_cut_deck_catalog_R;
    tr_tensor_diagonal_grammar_cut_deck_catalog_sock; TR_TENSOR_DIAGONAL_GREP_TAG_ALT]);;

let TR_TENSOR_DIAGONAL_GREP_BEFORE_NONEMPTY = prove
 (`!b cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
    (Ix:num->bool) f.
     tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\ FINITE Ix /\
     (!i. i IN Ix ==> f i IN tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C) /\
     tr_tensor_diagonal_grammar_cut_deck_catalog_before (tr_tensor_diagonal_multiset_tab Ix f) = tr_tensor_diagonal_mempty
     ==> tr_tensor_diagonal_grammar_cut_deck_catalog_after C (tr_tensor_diagonal_multiset_tab Ix f) = tr_tensor_diagonal_mempty`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `Ix:num->bool = {}` THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_after;
     TR_TENSOR_DIAGONAL_MULTISET_BIND_TAB; NSUM_CLAUSES;
     tr_tensor_diagonal_mempty];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `i0:num` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
  SUBGOAL_THEN `?a:R. ~(FST ((f:num->(R->num)#num) i0) a = 0)` STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[tr_tensor_diagonal_mempty; FUN_EQ_THM; TR_TENSOR_DIAGONAL_GZIP_MEMPTY;
      TR_TENSOR_DIAGONAL_GREP_TAG_ALT; TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_DESC_SIZE_POS];
    ALL_TAC] THEN
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_before;
    TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
    tr_tensor_diagonal_grammar_cut_deck_flat; TR_TENSOR_DIAGONAL_MULTISET_BIND_TAB;
      tr_tensor_diagonal_mempty;
      NSUM_EQ_0_IFF]);;

let TR_TENSOR_DIAGONAL_GREP_AFTER_TAB = prove
 (`!b cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
    (Ix:J->bool) f.
     tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\ FINITE Ix /\
     (!i. i IN Ix ==> f i IN tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C)
     ==> tr_tensor_diagonal_grammar_cut_deck_catalog_after C (tr_tensor_diagonal_multiset_tab Ix f) =
         tr_tensor_diagonal_multiset_tab
           (tr_tensor_diagonal_window_vert Ix
              (tr_tensor_diagonal_grammar_zipper_windows (tr_tensor_diagonal_grammar_cut_deck_catalog_win C) f))
           (tr_tensor_diagonal_grammar_zipper_present f) /\
         FINITE (tr_tensor_diagonal_window_vert Ix
              (tr_tensor_diagonal_grammar_zipper_windows (tr_tensor_diagonal_grammar_cut_deck_catalog_win C) f)) /\
         (!v. v IN tr_tensor_diagonal_window_vert Ix
                     (tr_tensor_diagonal_grammar_zipper_windows (tr_tensor_diagonal_grammar_cut_deck_catalog_win C) f)
              ==> tr_tensor_diagonal_grammar_zipper_present f v IN tr_tensor_diagonal_grammar_cut_deck_catalog_R b cap L C)`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_TAG_ALT; tr_tensor_diagonal_window;
    tr_tensor_diagonal_grammar_cut_deck_catalog_after;
    TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_TAB_PRESENT; tr_tensor_diagonal_window_vert;
      TR_TENSOR_DIAGONAL_GPROJ_FINITE_SIGMA;
    tr_tensor_diagonal_grammar_zipper_windows; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA;
      tr_tensor_diagonal_grammar_cut_deck_catalog_R;
    tr_tensor_diagonal_grammar_zipper_present]);;

let TR_TENSOR_DIAGONAL_GREP_TAG_FACTS_TAC =
  SUBGOAL_THEN `!i. i IN Ix ==>
      FST ((f:num->(R->num)#num) i) IN tr_tensor_diagonal_grammar_cut_deck_desc b cap (L:(D,I,K,R,S)tr_tensor_diagonal_grammar_cut_deck) /\
      SND (f i) < tr_tensor_diagonal_grammar_cut_deck_catalog_count (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) (FST (f i)) /\
      tr_tensor_diagonal_grammar_cut_deck_alt b cap L (FST (f i))
        (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (FST (f i)) (SND (f i))) /\
      tr_tensor_diagonal_window b (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L (FST (f i)))
        (tr_tensor_diagonal_grammar_cut_deck_catalog_win C (f i))`
  (LABEL_TAC "tag") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GREP_TAG_ALT THEN ASM_SIMP_TAC[]; ALL_TAC];;

let TR_TENSOR_DIAGONAL_GREP_EXISTS_TAB_TAC =
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_multiset" with _ -> false)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`Ix:num->bool`; `f:num->(R->num)#num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM);;

let TR_TENSOR_DIAGONAL_GREP_AFTER_MULTISET = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) p.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C) p
     ==> tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_catalog_R b cap L C)
           (tr_tensor_diagonal_grammar_cut_deck_catalog_after C p) /\
         tr_tensor_diagonal_multiset (tr_tensor_diagonal_knit_R (tr_tensor_diagonal_grammar_cut_deck_knit L))
           (tr_tensor_diagonal_grammar_cut_deck_catalog_before p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN TR_TENSOR_DIAGONAL_GREP_EXISTS_TAB_TAC THEN CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_AFTER_TAB; TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET];
    TR_TENSOR_DIAGONAL_GREP_TAG_FACTS_TAC THEN
    ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_before;
      TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB] THEN
    MP_TAC(ISPECL [`b:num`; `cap:num`; `L:cut_deck`; `Ix:num->bool`;
                   `\i. FST ((f:num->(R->num)#num) i)`] TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_TAB_PRESENT) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET; TR_TENSOR_DIAGONAL_GREP_FINITE_VERT;
      tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA;
      tr_tensor_diagonal_grammar_cut_deck_present; tr_tensor_diagonal_grammar_cut_deck_windows;
      TR_TENSOR_DIAGONAL_GREP_DESC_FACTS]]);;

let TR_TENSOR_DIAGONAL_GREP_PACK_MULTISET = prove
 (`!(Tx:T->bool) (W:T->(A)tr_tensor_diagonal_window) m.
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_window_vert Tx W) m
     ==> tr_tensor_diagonal_multiset Tx (tr_tensor_diagonal_grammar_zipper_pack W m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_multiset] THEN STRIP_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_zipper_pack] THEN
  SUBGOAL_THEN `FINITE (tr_tensor_diagonal_msupp
                  (tr_tensor_diagonal_mfilter (\r. tr_tensor_diagonal_grammar_zipper_leader (W:T->(A)tr_tensor_diagonal_window) (FST r) = r)
                     (m:T#A->num)))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `tr_tensor_diagonal_msupp (m:T#A->num)` THEN
    ASM_REWRITE_TAC[SUBSET; tr_tensor_diagonal_msupp; tr_tensor_diagonal_mfilter; IN_ELIM_THM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GZIP_MMAP_SUPP; FINITE_IMAGE; SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[tr_tensor_diagonal_msupp; tr_tensor_diagonal_mfilter; IN_ELIM_THM] THEN
  X_GEN_TAC `r:T#A` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `tr_tensor_diagonal_msupp (m:T#A->num) SUBSET tr_tensor_diagonal_window_vert Tx W` THEN
  ASM_SIMP_TAC[SUBSET; tr_tensor_diagonal_msupp; IN_ELIM_THM; tr_tensor_diagonal_window_vert;
    TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_SOUND = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
     (V:A->bool) G g.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     FINITE V /\ ~(V = {}) /\ tr_tensor_diagonal_map V G /\
     (!v. v IN V ==> g v IN tr_tensor_diagonal_grammar_cut_deck_catalog_R b cap L C) /\
     tr_tensor_diagonal_map_match V G (tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_cut_deck_catalog_sock b cap L C) g) /\
     tr_tensor_diagonal_mmap (tr_tensor_diagonal_grammar_cut_deck_catalog_terminal C) (tr_tensor_diagonal_multiset_tab V g)
       (SOME 0) <= 1
     ==> (!d e. d IN tr_tensor_diagonal_dart V /\ e IN tr_tensor_diagonal_dart V /\
                tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_cut_deck_catalog_sock b cap L C) g d =
                tr_tensor_diagonal_on_ports (tr_tensor_diagonal_grammar_cut_deck_catalog_sock b cap L C) g e
                ==> d = e) /\
         tr_tensor_diagonal_map_panel b V G (tr_tensor_diagonal_grammar_cut_deck_catalog_terminal C o g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_CUT_KNIT) THEN
  SUBGOAL_THEN `tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_catalog_R b cap
                  (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog))
                  (tr_tensor_diagonal_multiset_tab (V:A->bool) g) /\
                tr_tensor_diagonal_bal (tr_tensor_diagonal_grammar_cut_deck_catalog_sock b cap L C) (tr_tensor_diagonal_multiset_tab V g)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET; TR_TENSOR_DIAGONAL_BAL_TAB] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `p = tr_tensor_diagonal_grammar_zipper_pack (tr_tensor_diagonal_grammar_cut_deck_catalog_win
                    (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)) (tr_tensor_diagonal_multiset_tab (V:A->bool) g)` THEN
  SUBGOAL_THEN `tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap
                   (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog))
                  (p:(R->num)#num->num) /\
                tr_tensor_diagonal_grammar_cut_deck_catalog_after C p = tr_tensor_diagonal_multiset_tab (V:A->bool) g`
  STRIP_ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_PACK_MULTISET;
     tr_tensor_diagonal_grammar_cut_deck_catalog_R;
     TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_AFTER_PACK];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_BAL_AFTER) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_OBS_AFTER) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_AFTER_MULTISET) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_knit_roots (tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck))
                  (tr_tensor_diagonal_grammar_cut_deck_catalog_before (p:(R->num)#num->num)) <= 1` ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_KNIT_ROOTS_OBS; TR_TENSOR_DIAGONAL_COUNT_OBSERVATIONS;
     TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_multiset" &&
        rand(concl th) = `p:(R->num)#num->num` with _ -> false)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> is_eq(concl th) && rand(concl th) = `p:(R->num)#num->num`)) THEN
  TR_TENSOR_DIAGONAL_GREP_TAG_FACTS_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_grammar_cut_deck_catalog_before (tr_tensor_diagonal_multiset_tab (Ix:num->bool) (f:num->(R->num)#num)) =
                tr_tensor_diagonal_grammar_cut_deck_flat (tr_tensor_diagonal_multiset_tab Ix (\i. FST (f i)))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_before; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB]; ALL_TAC] THEN
  MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck)`;
                 `tr_tensor_diagonal_grammar_cut_deck_flat (tr_tensor_diagonal_multiset_tab (Ix:num->bool) (\i. FST ((f:num->(R->num)#num) i)))`]
    TR_TENSOR_DIAGONAL_KNIT_EXISTS_UNIQUE_VALID) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_BEFORE_NONEMPTY) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(V:A->bool = {})` THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
  DISCH_THEN(X_CHOOSE_TAC `v:A`) THEN
  DISCH_THEN(MP_TAC o C AP_THM `(g:A->((R->num)#num)#num) v`) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_mempty; tr_tensor_diagonal_multiset_tab; CARD_EQ_0;
    FINITE_RESTRICT] THEN ASM_SMT_TAC[MEMBER_NOT_EMPTY];
    DISCH_THEN(X_CHOOSE_THEN `x:num->bool`
      (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o CONJUNCT1)))] THEN
  SUBGOAL_THEN `?wir. tr_tensor_diagonal_grammar_cut_deck_exhibit b cap (L:cut_deck)
                       (tr_tensor_diagonal_grammar_cut_deck_flat (tr_tensor_diagonal_multiset_tab (Ix:num->bool) (\i. FST ((f:num->(R->num)#num) i))))
                       Ix (\i. FST (f i)) wir`
  (X_CHOOSE_TAC `wir:num#num->num#num`) THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_exhibit] THEN
    MP_TAC(ISPECL [`b:num`; `rate:num`; `cap:num`; `L:cut_deck`; `Ix:num->bool`;
                   `\i. FST ((f:num->(R->num)#num) i)`] TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_BAL_FLAT) THEN
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_IN_BAL_TAB; TR_TENSOR_DIAGONAL_GZIP_CARD_STUBS;
      tr_tensor_diagonal_window_wiring; tr_tensor_diagonal_fits];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:num`; `rate:num`; `cap:num`; `L:cut_deck`; `x:num->bool`;
                 `tr_tensor_diagonal_grammar_cut_deck_flat (tr_tensor_diagonal_multiset_tab (Ix:num->bool) (\i. FST ((f:num->(R->num)#num) i)))`;
                 `Ix:num->bool`; `\i. FST ((f:num->(R->num)#num) i)`; `wir:num#num->num#num`]
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_FACTS) THEN
  ASM_REWRITE_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM] THEN STRIP_TAC THEN
  UNDISCH_THEN
   `!p. tr_tensor_diagonal_multiset
          (tr_tensor_diagonal_grammar_cut_deck_desc b cap
             (L:cut_deck)) p /\
        tr_tensor_diagonal_grammar_cut_deck_flat p =
        tr_tensor_diagonal_grammar_cut_deck_flat
          (tr_tensor_diagonal_multiset_tab (Ix:num->bool)
             (\i. FST ((f:num->(R->num)#num) i)))
        ==> p = tr_tensor_diagonal_multiset_tab Ix (\i. FST (f i))`
   (K ALL_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_grammar_cut_deck_exhibit] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_grammar_cut_deck_exhibit" with _ -> false)) THEN
  MP_TAC(ISPECL [`b:num`; `cap:num`; `L:cut_deck`;
                 `C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog`; `Ix:num->bool`; `f:num->(R->num)#num`]
    TR_TENSOR_DIAGONAL_GREP_AFTER_TAB) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TR_TENSOR_DIAGONAL_GREP_ARITY_FST; tr_tensor_diagonal_grammar_cut_deck_exhibit_disk]) THEN
  SUBGOAL_THEN `!i. i IN Ix ==> tr_tensor_diagonal_window b (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap (L:cut_deck) (FST ((f:num->(R->num)#num) i)))
                    (tr_tensor_diagonal_grammar_zipper_windows (tr_tensor_diagonal_grammar_cut_deck_catalog_win (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)) f i)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[tr_tensor_diagonal_grammar_zipper_windows]; ALL_TAC] THEN
  MP_TAC(ISPECL [`b:num`; `tr_tensor_diagonal_window_vert (Ix:num->bool) (tr_tensor_diagonal_grammar_zipper_windows (tr_tensor_diagonal_grammar_cut_deck_catalog_win (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)) (f:num->(R->num)#num))`;
                 `V:A->bool`;
                 `tr_tensor_diagonal_window_glue (\i. tr_tensor_diagonal_grammar_cut_deck_desc_k b cap (L:cut_deck) (FST ((f:num->(R->num)#num) i)))
                    (tr_tensor_diagonal_grammar_zipper_windows (tr_tensor_diagonal_grammar_cut_deck_catalog_win (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)) f) wir`;
                 `G:A#num->A#num`;
                 `tr_tensor_diagonal_grammar_cut_deck_catalog_sock b cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)`;
                 `tr_tensor_diagonal_grammar_zipper_present (f:num->(R->num)#num):num#num->((R->num)#num)#num`; `g:A->((R->num)#num)#num`;
                 `tr_tensor_diagonal_grammar_cut_deck_catalog_terminal (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)`]
    TR_TENSOR_DIAGONAL_MAP_MATCH_TRANSFER) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TR_TENSOR_DIAGONAL_WINDOW_GLUE_MAP THEN EXISTS_TAC `b:num` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_sock] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_MATCHES_GLUE THEN EXISTS_TAC `b:num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_grammar_zipper_windows]) THEN ASM_SIMP_TAC[];
    REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_sock] THEN
  MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_INJECTIVE_SOCK THEN
  ASM_SMT_TAC[];
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_GZIP_PANEL_CONG THEN
  EXISTS_TAC `tr_tensor_diagonal_window_glue (\i. tr_tensor_diagonal_grammar_cut_deck_desc_k b cap (L:cut_deck) (FST ((f:num->(R->num)#num) i)))
                    (tr_tensor_diagonal_grammar_zipper_windows (tr_tensor_diagonal_grammar_cut_deck_catalog_win (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)) f) wir` THEN
  EXISTS_TAC `tr_tensor_diagonal_window_terminals
                    (tr_tensor_diagonal_grammar_zipper_windows (tr_tensor_diagonal_grammar_cut_deck_catalog_win (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)) (f:num->(R->num)#num))` THEN
  ASM_SMT_TAC[o_THM; tr_tensor_diagonal_window_terminals; tr_tensor_diagonal_grammar_zipper_present;
    tr_tensor_diagonal_grammar_zipper_windows; tr_tensor_diagonal_grammar_cut_deck_catalog_terminal;
    TR_TENSOR_DIAGONAL_WINDOW_GLUE_SUBS; tr_tensor_diagonal_grammar_cut_deck_windows;
    TR_TENSOR_DIAGONAL_GREP_DESC_FACTS; tr_tensor_diagonal_grammar_cut_deck_alt;
    tr_tensor_diagonal_grammar_cut_deck_catalog_win]]);;

(* The expanded deck: a record is a vertex of a tagged window.               *)

let tr_tensor_diagonal_grammar_cut_deck_catalog_output = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap (L:cut_deck)
     (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) =
    tr_tensor_diagonal_mk_deck
      (tr_tensor_diagonal_mk_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_R b cap L C)
         (tr_tensor_diagonal_grammar_cut_deck_catalog_terminal C)
         (tr_tensor_diagonal_grammar_cut_deck_catalog_bit C)
         (tr_tensor_diagonal_grammar_zipper_key (tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C)
            (tr_tensor_diagonal_grammar_cut_deck_catalog_win C)
            (tr_tensor_diagonal_knit_K (tr_tensor_diagonal_grammar_cut_deck_knit L)))
         (tr_tensor_diagonal_grammar_cut_deck_catalog_sock b cap L C)
         (\r:((R->num)#num)#num.
            if SND r = (@v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_catalog_win C (FST r)))
            then tr_tensor_diagonal_grammar_cut_deck_catalog_charge C (FST (FST r)) (SND (FST r))
            else (\e:E. &0))
         (\r:((R->num)#num)#num.
            tr_tensor_diagonal_grammar_cut_deck_alt_heat
              (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (FST (FST r)) (SND (FST r))) (SND r)))
      (\r:((R->num)#num)#num.
         tr_tensor_diagonal_grammar_cut_deck_alt_rule
           (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (FST (FST r)) (SND (FST r))) (SND r))`;;

let TR_TENSOR_DIAGONAL_GREP_CATALOG_R_FACTS = prove
 (`!b cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) r.
     tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     r IN tr_tensor_diagonal_grammar_cut_deck_catalog_R b cap L C
     ==> FST r IN tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C /\
         SND r IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_catalog_win C (FST r))`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_R; tr_tensor_diagonal_window_vert;
              TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA] THEN MESON_TAC[]);;

let TR_TENSOR_DIAGONAL_GREP_OUTPUT_ACC = prove
 (`!b cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog).
     tr_tensor_diagonal_knit_R (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) =
       tr_tensor_diagonal_grammar_cut_deck_catalog_R b cap L C /\
     tr_tensor_diagonal_knit_terminal (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) =
       tr_tensor_diagonal_grammar_cut_deck_catalog_terminal C /\
     tr_tensor_diagonal_knit_bit (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) =
       tr_tensor_diagonal_grammar_cut_deck_catalog_bit C /\
     tr_tensor_diagonal_knit_K (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) =
       tr_tensor_diagonal_grammar_zipper_key (tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C)
         (tr_tensor_diagonal_grammar_cut_deck_catalog_win C) (tr_tensor_diagonal_knit_K (tr_tensor_diagonal_grammar_cut_deck_knit L)) /\
     tr_tensor_diagonal_knit_sock (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) =
       tr_tensor_diagonal_grammar_cut_deck_catalog_sock b cap L C /\
     tr_tensor_diagonal_knit_charge (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) =
       (\r:((R->num)#num)#num.
            if SND r = (@v. v IN tr_tensor_diagonal_window_V (tr_tensor_diagonal_grammar_cut_deck_catalog_win C (FST r)))
            then tr_tensor_diagonal_grammar_cut_deck_catalog_charge C (FST (FST r)) (SND (FST r))
            else (\e:E. &0)) /\
     tr_tensor_diagonal_knit_heat (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) =
       (\r:((R->num)#num)#num.
            tr_tensor_diagonal_grammar_cut_deck_alt_heat
              (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (FST (FST r)) (SND (FST r))) (SND r)) /\
     tr_tensor_diagonal_deck_rule (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C) =
       (\r:((R->num)#num)#num.
         tr_tensor_diagonal_grammar_cut_deck_alt_rule
           (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (FST (FST r)) (SND (FST r))) (SND r))`,
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_output; tr_tensor_diagonal_deck_knit; tr_tensor_diagonal_deck_rule;
              tr_tensor_diagonal_knit_R; tr_tensor_diagonal_knit_terminal; tr_tensor_diagonal_knit_bit;
              tr_tensor_diagonal_knit_K; tr_tensor_diagonal_knit_sock; tr_tensor_diagonal_knit_charge;
              tr_tensor_diagonal_knit_heat]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_OUTPUT = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog).
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C
     ==> tr_tensor_diagonal_deck b (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GREP_CUT_KNIT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CARD_DESC) THEN
  REWRITE_TAC[tr_tensor_diagonal_deck; tr_tensor_diagonal_knit; TR_TENSOR_DIAGONAL_GREP_OUTPUT_ACC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_R; tr_tensor_diagonal_window_vert] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_GPROJ_FINITE_SIGMA THEN CONJ_TAC THENL
     [REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_Tag] THEN
      MATCH_MP_TAC TR_TENSOR_DIAGONAL_GPROJ_FINITE_SIGMA THEN
      ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_J; FINITE_NUMSEG_LT];
      ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_TAG_ALT; tr_tensor_diagonal_window]];
    ASM_SMT_TAC[tr_tensor_diagonal_knit];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_CATALOG_R_FACTS; TR_TENSOR_DIAGONAL_GREP_TAG_ALT;
      tr_tensor_diagonal_window; tr_tensor_diagonal_grammar_cut_deck_catalog_terminal];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_sock] THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_SOCK_KEY THEN EXISTS_TAC `b:num` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[tr_tensor_diagonal_grammar_cut_deck_catalog_R]) THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_TAG_ALT];
      MAP_EVERY X_GEN_TAC [`t:(R->num)#num`; `s:num`] THEN STRIP_TAC THEN
      REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_edge;
        tr_tensor_diagonal_grammar_cut_deck_desc_edge;
                  tr_tensor_diagonal_on_ports] THEN
      ASM_SMT_TAC[tr_tensor_diagonal_knit; TR_TENSOR_DIAGONAL_GREP_DESC_FACTS;
        tr_tensor_diagonal_window; TR_TENSOR_DIAGONAL_MAP_IN_DART;
          TR_TENSOR_DIAGONAL_GREP_TAG_ALT]];
    MAP_EVERY X_GEN_TAC [`V:num->bool`; `G:num#num->num#num`; `g:num->((R->num)#num)#num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_SOUND THEN
    MAP_EVERY EXISTS_TAC [`rate:num`] THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB] THEN
    ASM_SMT_TAC[o_DEF];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_CATALOG_R_FACTS; TR_TENSOR_DIAGONAL_GREP_TAG_ALT;
      tr_tensor_diagonal_grammar_cut_deck_alt;
      tr_tensor_diagonal_grammar_cut_deck_catalog_win];
    ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_CATALOG_R_FACTS; TR_TENSOR_DIAGONAL_GREP_TAG_ALT;
      tr_tensor_diagonal_grammar_cut_deck_alt;
      tr_tensor_diagonal_grammar_cut_deck_catalog_win]]);;






let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_VALID_AFTER = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) x p.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C) p
     ==> (tr_tensor_diagonal_knit_valid
            (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) x
            (tr_tensor_diagonal_grammar_cut_deck_catalog_after C p) <=>
          tr_tensor_diagonal_knit_valid (tr_tensor_diagonal_grammar_cut_deck_knit L) x
            (tr_tensor_diagonal_grammar_cut_deck_catalog_before p))`,
  ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_AFTER_MULTISET; TR_TENSOR_DIAGONAL_KNIT_VALID_OBS;
    TR_TENSOR_DIAGONAL_GREP_OUTPUT_ACC;
    tr_tensor_diagonal_knit_obs; TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_OBS_AFTER;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_BAL_AFTER]);;

let tr_tensor_diagonal_grammar_cut_deck_catalog_back = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_back (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
     (u:((R->num)#num)#num->num) =
    tr_tensor_diagonal_grammar_cut_deck_catalog_before
      (tr_tensor_diagonal_grammar_zipper_pack (tr_tensor_diagonal_grammar_cut_deck_catalog_win C) u)`;;


let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_BACK_CFG = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) x u.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     u IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) x
     ==> tr_tensor_diagonal_grammar_cut_deck_catalog_back C u IN
         tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit L) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM] THEN
    ASM_SMT_TAC[tr_tensor_diagonal_knit_valid;
    TR_TENSOR_DIAGONAL_GREP_OUTPUT_ACC; TR_TENSOR_DIAGONAL_GREP_PACK_MULTISET;
      tr_tensor_diagonal_grammar_cut_deck_catalog_R;
    tr_tensor_diagonal_grammar_cut_deck_catalog_back;
      TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_VALID_AFTER;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_AFTER_PACK]);;

let tr_tensor_diagonal_grammar_cut_deck_catalog_choices = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_choices (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
     (Ix:J->bool) (d:J->R->num) =
    cartesian_product Ix (\i. tr_tensor_diagonal_grammar_cut_deck_catalog_J C (d i))`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog_tag = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_tag (d:J->R->num) (j:J->num) i = (d i, j i)`;;

let tr_tensor_diagonal_grammar_cut_deck_catalog_expand = new_definition
 `tr_tensor_diagonal_grammar_cut_deck_catalog_expand (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
     (Ix:J->bool) (d:J->R->num) (j:J->num) =
    tr_tensor_diagonal_grammar_cut_deck_catalog_after C
      (tr_tensor_diagonal_multiset_tab Ix (tr_tensor_diagonal_grammar_cut_deck_catalog_tag d j))`;;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_BEFORE_TAGS = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
     x c (Ix:J->bool) d wir j.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit L) x /\
     tr_tensor_diagonal_grammar_cut_deck_exhibit b cap L c Ix d wir /\
     j IN tr_tensor_diagonal_grammar_cut_deck_catalog_choices C Ix d
     ==> tr_tensor_diagonal_grammar_cut_deck_catalog_before
           (tr_tensor_diagonal_multiset_tab Ix (tr_tensor_diagonal_grammar_cut_deck_catalog_tag d j)) = c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_exhibit] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_before; TR_TENSOR_DIAGONAL_MULTISET_MAP_TAB;
               tr_tensor_diagonal_grammar_cut_deck_catalog_tag; ETA_AX]);;

let TR_TENSOR_DIAGONAL_GREP_TAGS_IN = prove
 (`!b cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
    (Ix:J->bool) d j.
     (!i. i IN Ix ==> d i IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L) /\
     j IN tr_tensor_diagonal_grammar_cut_deck_catalog_choices C Ix d
     ==> !i. i IN Ix ==> tr_tensor_diagonal_grammar_cut_deck_catalog_tag d j i IN
                         tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_choices; IN_CARTESIAN_PRODUCT;
    tr_tensor_diagonal_grammar_cut_deck_catalog_tag;
      tr_tensor_diagonal_grammar_cut_deck_catalog_Tag;
    TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_EXPAND_CFG = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
     x c (Ix:J->bool) d wir j.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit L) x /\
     tr_tensor_diagonal_grammar_cut_deck_exhibit b cap L c Ix d wir /\
     j IN tr_tensor_diagonal_grammar_cut_deck_catalog_choices C Ix d
     ==> tr_tensor_diagonal_grammar_cut_deck_catalog_expand C Ix d j IN
         tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) x /\
         tr_tensor_diagonal_grammar_cut_deck_catalog_back C (tr_tensor_diagonal_grammar_cut_deck_catalog_expand C Ix d j) = c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_grammar_cut_deck_exhibit] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_grammar_cut_deck_exhibit" with _ -> false)) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_TAGS_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap
                   (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog))
                  (tr_tensor_diagonal_multiset_tab (Ix:J->bool) (tr_tensor_diagonal_grammar_cut_deck_catalog_tag d j))`
  ASSUME_TAC THENL [MATCH_MP_TAC TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_expand; tr_tensor_diagonal_grammar_cut_deck_catalog_back] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_PACK_AFTER] THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_BEFORE_TAGS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_VALID_AFTER;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_BEFORE_TAGS] THEN
  UNDISCH_TAC `c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit (L:cut_deck)) x` THEN
  REWRITE_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_EQUIV = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
     x c (Ix:J->bool) d wir.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit L) x /\
     tr_tensor_diagonal_grammar_cut_deck_exhibit b cap L c Ix d wir
     ==> BIJ (tr_tensor_diagonal_grammar_cut_deck_catalog_expand C Ix d)
           (tr_tensor_diagonal_grammar_cut_deck_catalog_choices C Ix d)
           {u | u IN tr_tensor_diagonal_knit_cfg
                       (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) x /\
                tr_tensor_diagonal_grammar_cut_deck_catalog_back C u = c}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_EXHIBIT_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_grammar_cut_deck_exhibit] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_grammar_cut_deck_exhibit" with _ -> false)) THEN
  REWRITE_TAC[BIJ; INJ; SURJ; IN_ELIM_THM] THEN
  MATCH_MP_TAC(TAUT `a /\ b /\ c ==> (a /\ b) /\ (a /\ c)`) THEN REPEAT CONJ_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_EXPAND_CFG];
    MAP_EVERY X_GEN_TAC [`j:J->num`; `k:J->num`] THEN STRIP_TAC THEN
    MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_TAGS_IN) THEN
    MP_TAC(ISPECL [`b:num`; `cap:num`; `L:cut_deck`;
                   `C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog`; `Ix:J->bool`; `d:J->R->num`; `k:J->num`]
      TR_TENSOR_DIAGONAL_GREP_TAGS_IN) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `tr_tensor_diagonal_multiset_tab (Ix:J->bool) (tr_tensor_diagonal_grammar_cut_deck_catalog_tag (d:J->R->num) j) =
                  tr_tensor_diagonal_multiset_tab Ix (tr_tensor_diagonal_grammar_cut_deck_catalog_tag d k)`
    MP_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_PACK_AFTER;
       TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET;
       tr_tensor_diagonal_grammar_cut_deck_catalog_expand];
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`Ix:J->bool`; `d:J->R->num`; `FST:(R->num)#num->R->num`;
                   `tr_tensor_diagonal_grammar_cut_deck_catalog_tag (d:J->R->num) (j:J->num)`;
                   `tr_tensor_diagonal_grammar_cut_deck_catalog_tag (d:J->R->num) (k:J->num)`]
      TR_TENSOR_DIAGONAL_MULTISET_TAB_EXT) THEN
    ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_tag;
      tr_tensor_diagonal_grammar_cut_deck_catalog_choices; IN_CARTESIAN_PRODUCT;
      TR_TENSOR_DIAGONAL_GSOCK_EXTENSIONAL; FUN_EQ_THM];
    X_GEN_TAC `u:((R->num)#num)#num->num` THEN
    REWRITE_TAC[tr_tensor_diagonal_knit_cfg; IN_ELIM_THM; tr_tensor_diagonal_knit_valid; TR_TENSOR_DIAGONAL_GREP_OUTPUT_ACC] THEN
    STRIP_TAC THEN
    ABBREV_TAC `p = tr_tensor_diagonal_grammar_zipper_pack (tr_tensor_diagonal_grammar_cut_deck_catalog_win
                      (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)) (u:((R->num)#num)#num->num)` THEN
    SUBGOAL_THEN `tr_tensor_diagonal_multiset (tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap
                     (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog))
                    (p:(R->num)#num->num)` (LABEL_TAC "pm") THENL
     [EXPAND_TAC "p" THEN MATCH_MP_TAC TR_TENSOR_DIAGONAL_GREP_PACK_MULTISET THEN
      ASM_REWRITE_TAC[GSYM tr_tensor_diagonal_grammar_cut_deck_catalog_R];
      ALL_TAC] THEN
    SUBGOAL_THEN `tr_tensor_diagonal_grammar_cut_deck_catalog_after (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) p = u`
    ASSUME_TAC THENL
     [EXPAND_TAC "p" THEN ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_AFTER_PACK];
      ALL_TAC] THEN
    SUBGOAL_THEN `tr_tensor_diagonal_mmap FST (p:(R->num)#num->num) = tr_tensor_diagonal_multiset_tab (Ix:J->bool) (d:J->R->num)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      CONJ_TAC THENL
       [USE_THEN "pm" (STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_multiset; SUBSET;
          tr_tensor_diagonal_grammar_cut_deck_catalog_Tag; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA]) THEN
        ASM_SIMP_TAC[tr_tensor_diagonal_multiset; TR_TENSOR_DIAGONAL_GZIP_MMAP_SUPP;
          FINITE_IMAGE; SUBSET;
                     FORALL_IN_IMAGE];
        ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_back;
          tr_tensor_diagonal_grammar_cut_deck_catalog_before]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap (L:cut_deck)
                       (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)`;
                   `FST:(R->num)#num->R->num`; `p:(R->num)#num->num`; `Ix:J->bool`; `d:J->R->num`]
      TR_TENSOR_DIAGONAL_MULTISET_EXISTS_TAB_OF_MAP_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `g:J->(R->num)#num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `RESTRICTION (Ix:J->bool) (\i. SND ((g:J->(R->num)#num) i))` THEN CONJ_TAC THENL
     [ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_choices;
       RESTRICTION_IN_CARTESIAN_PRODUCT;
       tr_tensor_diagonal_grammar_cut_deck_catalog_Tag; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA];
      ALL_TAC] THEN
    REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_expand] THEN
    SUBGOAL_THEN `tr_tensor_diagonal_multiset_tab (Ix:J->bool)
                    (tr_tensor_diagonal_grammar_cut_deck_catalog_tag (d:J->R->num) (RESTRICTION Ix (\i. SND ((g:J->(R->num)#num) i)))) =
                  tr_tensor_diagonal_multiset_tab Ix g` SUBST1_TAC THENL
     [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GSOCK_TAB_CONG;
       tr_tensor_diagonal_grammar_cut_deck_catalog_tag;
       RESTRICTION];
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Accounting identities.                                                    *)
(* ------------------------------------------------------------------------- *)

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_CHARGE_CASES = prove
 (`!b cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) t v.
     tr_tensor_diagonal_knit_charge
       (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) (t,v) =
     tr_tensor_diagonal_grammar_cut_deck_catalog_charge C (FST t) (SND t) \/
     tr_tensor_diagonal_knit_charge
       (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) (t,v) =
     (\e. &0)`,
  ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_output; tr_tensor_diagonal_deck_knit;
    tr_tensor_diagonal_knit_charge]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_COST_TAG = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) t.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     t IN tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C
     ==> tr_tensor_diagonal_knit_cost
           (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C))
           (tr_tensor_diagonal_grammar_zipper_rows (tr_tensor_diagonal_grammar_cut_deck_catalog_win C) t) =
         tr_tensor_diagonal_grammar_cut_deck_catalog_charge C (FST t) (SND t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_TAG_ALT) THEN ASM_REWRITE_TAC[tr_tensor_diagonal_window] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_knit_cost; tr_tensor_diagonal_grammar_zipper_rows; TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB;
               TR_TENSOR_DIAGONAL_GREP_OUTPUT_ACC] THEN
  REWRITE_TAC[FUN_EQ_THM; COND_RATOR] THEN ASM_SMT_TAC[ISUM_DELTA]);;

let TR_TENSOR_DIAGONAL_GREP_ROWS_FACTS = prove
 (`!b cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) t.
     tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     t IN tr_tensor_diagonal_grammar_cut_deck_catalog_Tag b cap L C
     ==> tr_tensor_diagonal_multiset (:((R->num)#num)#num)
           (tr_tensor_diagonal_grammar_zipper_rows (tr_tensor_diagonal_grammar_cut_deck_catalog_win C) t) /\
         FINITE (tr_tensor_diagonal_msupp
           (tr_tensor_diagonal_grammar_zipper_rows (tr_tensor_diagonal_grammar_cut_deck_catalog_win C) t)) /\
         tr_tensor_diagonal_mcard (tr_tensor_diagonal_grammar_zipper_rows (tr_tensor_diagonal_grammar_cut_deck_catalog_win C) t) =
         tr_tensor_diagonal_grammar_cut_deck_alt_size (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (FST t) (SND t)) /\
         (!q. tr_tensor_diagonal_knit_mass
                (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) q
                (tr_tensor_diagonal_grammar_zipper_rows (tr_tensor_diagonal_grammar_cut_deck_catalog_win C) t) =
              tr_tensor_diagonal_grammar_cut_deck_alt_mass (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (FST t) (SND t)) q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_TAG_ALT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o
              GEN_REWRITE_RULE I [tr_tensor_diagonal_window]) THEN
  ASM_SIMP_TAC[tr_tensor_diagonal_grammar_zipper_rows; TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET;
    IN_UNIV; TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP; FINITE_IMAGE; TR_TENSOR_DIAGONAL_MULTISET_CARD_TAB;
    tr_tensor_diagonal_knit_mass; TR_TENSOR_DIAGONAL_MULTISET_NSUM_TAB;
    TR_TENSOR_DIAGONAL_GREP_OUTPUT_ACC] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_alt_size; tr_tensor_diagonal_grammar_cut_deck_alt_mass;
              tr_tensor_diagonal_grammar_cut_deck_catalog_win]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_ACCOUNTS = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
     x c (Ix:J->bool) d wir j q.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit L) x /\
     tr_tensor_diagonal_grammar_cut_deck_exhibit b cap L c Ix d wir /\
     j IN tr_tensor_diagonal_grammar_cut_deck_catalog_choices C Ix d
     ==> tr_tensor_diagonal_mcard (tr_tensor_diagonal_grammar_cut_deck_catalog_expand C Ix d j) =
         nsum Ix (\i. tr_tensor_diagonal_grammar_cut_deck_alt_size (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (d i) (j i))) /\
         tr_tensor_diagonal_knit_mass
           (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C)) q
           (tr_tensor_diagonal_grammar_cut_deck_catalog_expand C Ix d j) =
         nsum Ix (\i. tr_tensor_diagonal_grammar_cut_deck_alt_mass (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (d i) (j i)) q) /\
         tr_tensor_diagonal_knit_cost
           (tr_tensor_diagonal_deck_knit (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C))
           (tr_tensor_diagonal_grammar_cut_deck_catalog_expand C Ix d j) =
         (\e. isum Ix (\i. tr_tensor_diagonal_grammar_cut_deck_catalog_charge C (d i) (j i) e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_grammar_cut_deck_exhibit] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_grammar_cut_deck_exhibit" with _ -> false)) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_TAGS_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_expand; tr_tensor_diagonal_grammar_cut_deck_catalog_after] THEN
  ABBREV_TAC `f = tr_tensor_diagonal_grammar_cut_deck_catalog_tag (d:J->R->num) (j:J->num)` THEN
  SUBGOAL_THEN `!i:J. i IN Ix ==> (f:J->(R->num)#num) i = ((d:J->R->num) i, (j:J->num) i)` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_tag]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tr_tensor_diagonal_multiset (:(R->num)#num) (tr_tensor_diagonal_multiset_tab (Ix:J->bool) (f:J->(R->num)#num)) /\
    FINITE (tr_tensor_diagonal_msupp (tr_tensor_diagonal_multiset_tab Ix f)) /\
    (!y. y IN tr_tensor_diagonal_msupp (tr_tensor_diagonal_multiset_tab Ix f)
         ==> tr_tensor_diagonal_multiset (:((R->num)#num)#num)
               (tr_tensor_diagonal_grammar_zipper_rows (tr_tensor_diagonal_grammar_cut_deck_catalog_win (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)) y) /\
             FINITE (tr_tensor_diagonal_msupp
               (tr_tensor_diagonal_grammar_zipper_rows (tr_tensor_diagonal_grammar_cut_deck_catalog_win C) y)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_MULTISET_TAB_MULTISET; IN_UNIV; TR_TENSOR_DIAGONAL_GSOCK_TAB_SUPP; FINITE_IMAGE] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_ROWS_FACTS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GZIP_MCARD_MBIND; TR_TENSOR_DIAGONAL_KNIT_MASS_BIND; TR_TENSOR_DIAGONAL_KNIT_COST_BIND;
               TR_TENSOR_DIAGONAL_MULTISET_NSUM_TAB; TR_TENSOR_DIAGONAL_MULTISET_SUM_TAB] THEN
  ASM_SMT_TAC[NSUM_EQ; TR_TENSOR_DIAGONAL_GREP_ROWS_FACTS; ISUM_EQ;
    TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_COST_TAG]);;

let TR_TENSOR_DIAGONAL_GREP_ARITY_EQ = prove
 (`!b cap (L:cut_deck) (d:J->R->num).
     tr_tensor_diagonal_grammar_cut_deck_arity b cap L d = (\i. tr_tensor_diagonal_grammar_cut_deck_desc_k b cap L (d i))`,
  REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_grammar_cut_deck_arity]);;

let TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_WEIGHT = prove
 (`!b rate cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)
     x c (Ix:J->bool) d wir j l.
     tr_tensor_diagonal_grammar_cut_deck b rate cap L /\ tr_tensor_diagonal_grammar_cut_deck_catalog b cap L C /\
     c IN tr_tensor_diagonal_knit_cfg (tr_tensor_diagonal_grammar_cut_deck_knit L) x /\
     tr_tensor_diagonal_grammar_cut_deck_exhibit b cap L c Ix d wir /\
     j IN tr_tensor_diagonal_grammar_cut_deck_catalog_choices C Ix d /\
     (!d' j' v. d' IN tr_tensor_diagonal_grammar_cut_deck_desc b cap L /\
                j' < tr_tensor_diagonal_grammar_cut_deck_catalog_count C d' /\
                v IN tr_tensor_diagonal_window_V
                       (tr_tensor_diagonal_grammar_cut_deck_alt_W (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C d' j'))
                ==> tr_tensor_diagonal_local_rule_small
                      (tr_tensor_diagonal_grammar_cut_deck_alt_rule (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C d' j') v) l)
     ==> tr_tensor_diagonal_deck_weight (tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap L C) x
           (tr_tensor_diagonal_grammar_cut_deck_catalog_expand C Ix d j) =
         isum (tr_tensor_diagonal_grammar_cut_deck_exhibit_data b cap L Ix d wir l)
           (\y. iproduct Ix (\i. tr_tensor_diagonal_grammar_cut_deck_alt_value b cap L (d i)
                                   (tr_tensor_diagonal_grammar_cut_deck_catalog_alt C (d i) (j i))
                                   (tr_tensor_diagonal_window_boundary_get y i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[tr_tensor_diagonal_grammar_cut_deck_exhibit] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) = "tr_tensor_diagonal_grammar_cut_deck_exhibit" with _ -> false)) THEN
  MP_TAC(SPEC_ALL TR_TENSOR_DIAGONAL_GREP_TAGS_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`b:num`; `cap:num`; `L:cut_deck`;
                 `C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog`; `Ix:J->bool`;
                 `tr_tensor_diagonal_grammar_cut_deck_catalog_tag (d:J->R->num) (j:J->num)`]
    TR_TENSOR_DIAGONAL_GREP_AFTER_TAB) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN Ix ==>
      tr_tensor_diagonal_window b (tr_tensor_diagonal_grammar_cut_deck_desc_k b cap (L:cut_deck) ((d:J->R->num) i))
        (tr_tensor_diagonal_grammar_zipper_windows (tr_tensor_diagonal_grammar_cut_deck_catalog_win (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog))
           (tr_tensor_diagonal_grammar_cut_deck_catalog_tag d (j:J->num)) i) /\
      (j:J->num) i < tr_tensor_diagonal_grammar_cut_deck_catalog_count C (d i)`
  ASSUME_TAC THENL
   [ASM_SMT_TAC[TR_TENSOR_DIAGONAL_GREP_TAG_ALT; tr_tensor_diagonal_grammar_zipper_windows;
     tr_tensor_diagonal_grammar_cut_deck_catalog_tag];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`b:num`; `Ix:J->bool`;
                 `\i:J. tr_tensor_diagonal_grammar_cut_deck_desc_k b cap (L:cut_deck) ((d:J->R->num) i)`;
                 `tr_tensor_diagonal_grammar_zipper_windows (tr_tensor_diagonal_grammar_cut_deck_catalog_win (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog))
                    (tr_tensor_diagonal_grammar_cut_deck_catalog_tag (d:J->R->num) (j:J->num))`;
                 `wir:J#num->J#num`;
                 `tr_tensor_diagonal_grammar_cut_deck_catalog_output b cap (L:cut_deck) (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)`;
                 `x:num->bool`;
                 `tr_tensor_diagonal_grammar_cut_deck_catalog_expand (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog) (Ix:J->bool) (d:J->R->num) (j:J->num)`;
                 `tr_tensor_diagonal_grammar_zipper_present (tr_tensor_diagonal_grammar_cut_deck_catalog_tag (d:J->R->num) (j:J->num)):J#num->((R->num)#num)#num`;
                 `l:num`] TR_TENSOR_DIAGONAL_WINDOW_DECK_FACTOR) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[TR_TENSOR_DIAGONAL_GREP_ARITY_EQ]) THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_OUTPUT];
      ASM_SIMP_TAC[TR_TENSOR_DIAGONAL_GRAMMAR_CUT_DECK_CATALOG_EXPAND_CFG];
      ASM_REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_expand];
      REWRITE_TAC[TR_TENSOR_DIAGONAL_GREP_OUTPUT_ACC; tr_tensor_diagonal_grammar_cut_deck_catalog_sock] THEN
      MP_TAC(ISPECL [`b:num`; `Ix:J->bool`;
                     `\t:(R->num)#num. tr_tensor_diagonal_grammar_cut_deck_desc_k b cap (L:cut_deck) (FST t)`;
                     `tr_tensor_diagonal_grammar_cut_deck_catalog_win (C:(E,R,T)tr_tensor_diagonal_grammar_cut_deck_catalog)`;
                     `tr_tensor_diagonal_grammar_cut_deck_catalog_edge b cap (L:cut_deck)`;
                     `tr_tensor_diagonal_grammar_cut_deck_catalog_tag (d:J->R->num) (j:J->num)`; `wir:J#num->J#num`]
        TR_TENSOR_DIAGONAL_GRAMMAR_ZIPPER_MATCHES_GLUE) THEN
      SUBGOAL_THEN `tr_tensor_diagonal_grammar_zipper_stubs (tr_tensor_diagonal_grammar_cut_deck_catalog_edge b cap (L:cut_deck))
                      (tr_tensor_diagonal_grammar_cut_deck_catalog_tag (d:J->R->num) (j:J->num)) = tr_tensor_diagonal_grammar_cut_deck_stubs b cap L d`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; tr_tensor_diagonal_grammar_zipper_stubs; tr_tensor_diagonal_grammar_cut_deck_catalog_edge;
                    tr_tensor_diagonal_grammar_cut_deck_stubs; tr_tensor_diagonal_grammar_cut_deck_catalog_tag];
        ALL_TAC] THEN
      REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_tag] THEN
      ASM_SMT_TAC[tr_tensor_diagonal_grammar_cut_deck_catalog_tag;
        tr_tensor_diagonal_grammar_zipper_windows];
      ASM_SMT_TAC[tr_tensor_diagonal_window_vert; TR_TENSOR_DIAGONAL_GPROJ_IN_SIGMA;
        TR_TENSOR_DIAGONAL_GREP_OUTPUT_ACC;
        tr_tensor_diagonal_grammar_zipper_present; tr_tensor_diagonal_grammar_zipper_windows;
        tr_tensor_diagonal_grammar_cut_deck_catalog_tag;
          tr_tensor_diagonal_grammar_cut_deck_catalog_win]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_exhibit_data; TR_TENSOR_DIAGONAL_GREP_ARITY_EQ] THEN
  AP_TERM_TAC THEN ABS_TAC THEN MATCH_MP_TAC IPRODUCT_EQ THEN X_GEN_TAC `i:J` THEN DISCH_TAC THEN
  REWRITE_TAC[tr_tensor_diagonal_grammar_cut_deck_alt_value; TR_TENSOR_DIAGONAL_GREP_OUTPUT_ACC;
              tr_tensor_diagonal_grammar_zipper_present; tr_tensor_diagonal_grammar_zipper_windows;
              tr_tensor_diagonal_grammar_cut_deck_catalog_tag; tr_tensor_diagonal_grammar_cut_deck_catalog_win; ETA_AX]);;
