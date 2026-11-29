(** 翻訳の正しさ (前向きシミュレーション) の主張。

    補助補題とプログラム全体の定理は [Admitted] (未証明) のままであり、
    翻訳全体の正しさが証明済みという意味ではない。 *)
From Stdlib Require Import String ZArith List Lia.
From PyCert Require Import Common Python PythonSem.
From RocqPython Require Import MiniML MiniMLSem Translate.
Import ListNotations.

(** * 値・環境の対応関係

    関数 (クロージャ) は、「関数として同じ振る舞いをする」という論理関係ではなく、
    翻訳関係 (本体が翻訳の結果であり、環境が対応している) で定義する。
    論理関係は、帰納型の負の位置に現れて定義できないため。

    Python の変数名は、束縛の入れ子の深さで決まる ([Translate.v])。 *)

Inductive value_relation : ml_val -> pval -> Prop :=
| VR_cons g vs pvs :
    values_relation vs pvs -> value_relation (VCons g vs) (PyVTuple (PyVStr g :: pvs))
| VR_uint n :
    value_relation (VUint n) (PyVInt n)
| VR_dummy :
    value_relation VDummy PyVNone
| VR_clos env body py_env :
    environment_relation env py_env ->
    value_relation (VClos env body)
      (PyVClos py_env (PyLocal (nesting_depth env))
         (translate_aux (S (nesting_depth env)) body))
| VR_fix env defs i py_env fs :
    environment_relation env py_env ->
    translate_aux (nesting_depth env) (MLfix i defs) = PyLetRec fs i ->
    value_relation (VFix env defs i) (PyVRec py_env fs i)

with values_relation : list ml_val -> list pval -> Prop :=
| VsR_nil : values_relation [] []
| VsR_cons v pv vs pvs :
    value_relation v pv -> values_relation vs pvs ->
    values_relation (v :: vs) (pv :: pvs)

(** [environment_relation ml_env py_env]: MiniML の環境 [ml_env] (局所とグローバル) が、
    Python の環境 [py_env] に対応する。局所環境の、古い方から [k] 番目 ([k = 0, 1, ...]) の値は、
    Python の変数 [v(k)] の値に、各グローバル [g] は、変数 [PyGlobal g] の値に対応する。 *)
with environment_relation : environment -> penv -> Prop :=
| ER ml_env py_env :
    locals_relation (locals_of ml_env) py_env ->
    globals_relation (globals_of ml_env) py_env ->
    environment_relation ml_env py_env

(** 局所環境: 先頭の値は、それより古い値の数 ([length vs]) を番号とする変数 *)
with locals_relation : list ml_val -> penv -> Prop :=
| LR_nil py_env : locals_relation [] py_env
| LR_cons v vs py_env pv :
    plookup (PyLocal (length vs)) py_env = Some pv -> value_relation v pv ->
    locals_relation vs py_env ->
    locals_relation (v :: vs) py_env

with globals_relation : genv -> penv -> Prop :=
| GR G py_env :
    (forall g v, glookup G g = Some v ->
       exists pv, plookup (PyGlobal g) py_env = Some pv /\ value_relation v pv) ->
    globals_relation G py_env.

(** 評価結果の対応 (成功なら値が対応し、例外なら同じメッセージ) *)
Definition result_relation (ml_result : result ml_val) (py_result : result pval) : Prop :=
  match ml_result, py_result with
  | Ok v, Ok pv => value_relation v pv
  | Error m, Error m' => m = m'
  | _, _ => False
  end.

(** * 式の翻訳の正しさ *)

(** 対応する局所環境では、添字検索と名前検索の結果が対応する。
    局所変数が d 個あるとき、MiniML の添字 n は Python の名前 v(d - n) に移る。
    Python 環境に余分な束縛があっても、検索で得られる値の対応を保証する。 *)
Lemma locals_relation_lookup vs py_env n v :
  locals_relation vs py_env ->
  0 < n -> nth_error vs (pred n) = Some v ->
  exists pv, plookup (PyLocal (length vs - n)) py_env = Some pv /\
             value_relation v pv.
Proof.
  intros Hlocals; revert n v.
  induction Hlocals as [py_env | w ws py_env pw Hlookup Hvalue Htail IH];
    intros n v Hpos Hnth.
  - destruct n as [|[|n]]; cbn in *; try discriminate; lia.
  - destruct n as [|[|n]]; [lia | |].
    + cbn in Hnth; injection Hnth as Heq; subst v.
      cbn [length Nat.sub]; rewrite Nat.sub_0_r.
      exists pw; split; assumption.
    + change (exists pv,
        plookup (PyLocal (length ws - S n)) py_env = Some pv /\ value_relation v pv).
      apply IH; [lia | exact Hnth].
Qed.

(** 対応する値を新しく束縛すると、環境の対応が保たれる。
    MiniML では局所環境の先頭に値を追加し、Python では現在の深さ d に対応する
    名前 vd を束縛する。関数の引数と let の値の束縛に共通して使う。 *)
Lemma environment_relation_push ml_env py_env v pv :
  environment_relation ml_env py_env -> value_relation v pv ->
  environment_relation (push v ml_env)
    ((PyLocal (nesting_depth ml_env), pv) :: py_env).
Proof.
  intros Henv Hvalue.
  inversion Henv as [env pe Hlocals Hglobals]; subst.
  unfold nesting_depth.
  assert (Hfresh : forall vs pe,
    locals_relation vs pe -> length vs <= length (locals_of ml_env) ->
    locals_relation vs ((PyLocal (length (locals_of ml_env)), pv) :: pe)).
  { intros vs pe Hlocals'.
    induction Hlocals' as [pe | w ws pe pw Hlookup Hw Htail IH]; intros Hbound.
    - constructor.
    - econstructor; [| exact Hw | apply IH; cbn in Hbound; lia].
      cbn [plookup pident_eqb].
      assert (Hneq : Nat.eqb (length ws) (length (locals_of ml_env)) = false)
        by (apply Nat.eqb_neq; cbn in Hbound; lia).
      rewrite Hneq; exact Hlookup. }
  constructor; cbn [push locals_of globals_of].
  - econstructor.
    + cbn [plookup pident_eqb]; rewrite Nat.eqb_refl; reflexivity.
    + exact Hvalue.
    + apply Hfresh; [exact Hlocals | lia].
  - inversion Hglobals as [G pe Hlookup]; subst.
    constructor; intros g w Hg.
    destruct (Hlookup g w Hg) as [pw [Hpw Hw]].
    exists pw; split; [exact Hpw | exact Hw].
Qed.

(** match の分岐選択とフィールド束縛が、対応する本体の評価環境を作る。
    対象の評価結果が対応し、MiniML で分岐が選ばれたなら、その分岐の本体に
    対応する Python 環境が存在する。そこで本体を評価した結果は、翻訳した
    match 全体の結果になる。本体自身の意味保存はこの補題には含めず、
    呼び出し側で帰納仮説を適用する。結果 r は正常終了・例外のどちらでもよい。 *)
Lemma translate_case_context ml_env py_env scrut brs g vs pvs benv body :
  environment_relation ml_env py_env -> values_relation vs pvs ->
  find_branch g vs brs = Some (benv, body) ->
  pyevaluate py_env (translate_aux (nesting_depth ml_env) scrut)
    (Ok (PyVTuple (PyVStr g :: pvs))) ->
  let body_env := push_all benv ml_env in
  exists py_body_env, environment_relation body_env py_body_env /\
    forall r,
      pyevaluate py_body_env (translate_aux (nesting_depth body_env) body) r ->
      pyevaluate py_env (translate_aux (nesting_depth ml_env) (MLcase scrut brs)) r.
Proof.
Admitted.

(** 局所再帰関数の呼び出しが、対応する本体の評価環境を作る。
    関数値と引数が対応するなら、MiniML で引数と再帰群を追加した環境に
    対応する Python 環境が存在する。そこで本体を評価した結果は、Python の
    関数呼び出しの結果になる。本体自身の意味保存は帰納仮説に任せ、
    この補題は呼び出しの準備と結果の受け渡しを扱う。トップレベル再帰は対象外。 *)
Lemma recursive_call_context ml_env defs i body v pf pv :
  value_relation (VFix ml_env defs i) pf -> value_relation v pv ->
  nth_error defs i = Some (MLlam body) ->
  let body_env := push v (push_all (fix_values ml_env defs) ml_env) in
  exists py_body_env, environment_relation body_env py_body_env /\
    forall r,
      pyevaluate py_body_env (translate_aux (nesting_depth body_env) body) r ->
      pycall pf pv r.
Proof.
Admitted.

Scheme evaluate_mut := Induction for evaluate Sort Prop
with evaluate_list_mut := Induction for evaluate_list Sort Prop
with evaluate_application_mut := Induction for evaluate_application Sort Prop
with apply_closure_mut := Induction for apply_closure Sort Prop.

(** 式の正常終了の保存。評価の四つの関係を相互帰納法で扱う。
    match と局所再帰の二つの補助補題が未証明であることには注意。 *)
Lemma translate_aux_correct py_env ml_env ml_expr v :
  evaluate ml_env ml_expr (Ok v) ->
  environment_relation ml_env py_env ->
  exists pv,
    pyevaluate py_env (translate_aux (nesting_depth ml_env) ml_expr) (Ok pv) /\
    value_relation v pv.
Proof.
  intros Hevaluate.
  remember (Ok v) as r eqn:Heq in Hevaluate.
  revert v Heq py_env.
  apply evaluate_mut with (e := ml_env) (m := ml_expr) (r := r) (e0 := Hevaluate)
    (P := fun env e r _ =>
      forall v, r = Ok v -> forall py_env,
      environment_relation env py_env ->
      exists pv,
        pyevaluate py_env (translate_aux (nesting_depth env) e) (Ok pv) /\
        value_relation v pv)
    (P0 := fun env es r _ =>
      forall vs, r = Ok vs -> forall py_env,
      environment_relation env py_env ->
      exists pvs,
        pyevaluate_list py_env (map (translate_aux (nesting_depth env)) es) (Ok pvs) /\
        values_relation vs pvs)
    (P1 := fun env vf args r _ =>
      forall v, r = Ok v -> forall py_env pvf pf,
      environment_relation env py_env -> value_relation vf pvf ->
      pyevaluate py_env pf (Ok pvf) ->
      exists pv,
        pyevaluate py_env
          (fold_left PyCall (map (translate_aux (nesting_depth env)) args) pf) (Ok pv) /\
        value_relation v pv)
    (P2 := fun vf va r _ =>
      forall v, r = Ok v -> forall pf pa,
      value_relation vf pf -> value_relation va pa ->
      exists pv, pycall pf pa (Ok pv) /\ value_relation v pv);
    clear ml_env ml_expr r Hevaluate.
  - (* 局所変数 *)
    intros env n v Hpos Hnth v' Heq py_env Henv; inversion Heq; subst v'.
    destruct Henv as [env py_env Hlocals Hglobals].
    destruct (locals_relation_lookup _ _ n v Hlocals Hpos Hnth)
      as [pv [Hlookup Hvalue]].
    exists pv; split; [apply pyeval_name; exact Hlookup | exact Hvalue].
  - (* lambda *)
    intros env b v Heq py_env Henv; inversion Heq; subst.
    eexists; split; [apply pyeval_lambda | apply VR_clos; exact Henv].
  - (* 関数適用 *)
    intros env f args vf r Hf IHf Happ IHapp v Heq py_env Henv.
    destruct (IHf vf eq_refl py_env Henv) as [pf [Hpf Hrel]].
    change (exists pv, pyevaluate py_env
      (fold_left PyCall (map (translate_aux (nesting_depth env)) args)
        (translate_aux (nesting_depth env) f)) (Ok pv) /\ value_relation v pv).
    eapply IHapp; eauto.
  - intros env f args m Hf IHf v Heq; discriminate.
  - (* let *)
    intros env e1 e2 v r H1 IH1 H2 IH2 w Heq py_env Henv.
    destruct (IH1 v eq_refl py_env Henv) as [pv [Hpv Hrel]].
    destruct (IH2 w Heq _ (environment_relation_push env py_env v pv Henv Hrel))
      as [pw [Hpw Hw]].
    exists pw; split; [| exact Hw].
    cbn [translate_aux]; eapply pyeval_call.
    + apply pyeval_lambda.
    + exact Hpv.
    + apply pycall_clos; exact Hpw.
  - intros env e1 e2 m H1 IH1 v Heq; discriminate.
  - (* グローバル変数 *)
    intros env g v Hlookup w Heq py_env Henv; inversion Heq; subst.
    destruct Henv as [env py_env Hlocals Hglobals].
    inversion Hglobals as [G pe Hrelated]; subst.
    destruct (Hrelated g w Hlookup) as [pv [Hp Hrel]].
    exists pv; split; [apply pyeval_name; exact Hp | exact Hrel].
  - (* コンストラクタ *)
    intros env g args r Hargs IHargs v Heq py_env Henv.
    destruct r as [vs|m]; cbn [map_result] in Heq; inversion Heq; subst.
    destruct (IHargs vs eq_refl py_env Henv) as [pvs [Hpvs Hrel]].
    exists (PyVTuple (PyVStr g :: pvs)); split; [| constructor; exact Hrel].
    change (pyevaluate py_env
      (PyTuple (PyStr g :: map (translate_aux (nesting_depth env)) args))
      (Ok (PyVTuple (PyVStr g :: pvs)))).
    apply pyeval_tuple with (r := Ok (PyVStr g :: pvs)).
    apply pyeval_list_cons; [apply pyeval_str | exact Hpvs].
  - (* match *)
    intros env s brs g vs benv b r Hs IHs Hbranch Hb IHb v Heq py_env Henv.
    destruct (IHs (VCons g vs) eq_refl py_env Henv) as [ps [Hps Hrel]].
    inversion Hrel as [tag fields pfields Hfields | | | |]; subst.
    destruct (translate_case_context env py_env s brs g vs pfields benv b
      Henv Hfields Hbranch Hps) as [body_env [Hbodyenv Hcontext]].
    destruct (IHb v eq_refl body_env Hbodyenv) as [pv [Hpv Hvalue]].
    exists pv; split; [apply Hcontext; exact Hpv | exact Hvalue].
  - intros env s brs m Hs IHs v Heq; discriminate.
  - (* 局所再帰群の生成 *)
    intros env i defs Hi v Heq py_env Henv; inversion Heq; subst.
    cbn [translate_aux].
    eexists; split.
    + apply pyeval_letrec.
      match goal with
      | |- i < length (?go 0 defs) =>
          assert (Hlen : forall es j, length (go j es) = length es)
            by (induction es; intros j; cbn; auto);
          rewrite Hlen; exact Hi
      end.
    + apply VR_fix; [exact Henv | reflexivity].
  - intros env m v Heq; discriminate.
  - (* dummy *)
    intros env v Heq py_env Henv; inversion Heq; subst.
    eexists; split; [apply pyeval_none | apply VR_dummy].
  - (* magic *)
    intros env e r He IHe v Heq py_env Henv; apply (IHe v Heq py_env Henv).
  - (* 整数 *)
    intros env n v Heq py_env Henv; inversion Heq; subst.
    eexists; split; [apply pyeval_int | apply VR_uint].
  - (* 空の式列 *)
    intros env vs Heq py_env Henv; inversion Heq; subst.
    exists []; split; constructor.
  - (* 式列の先頭と残り *)
    intros env e es v vs He IHe Hes IHes ws Heq py_env Henv; inversion Heq; subst.
    destruct (IHe v eq_refl py_env Henv) as [pv [Hpv Hv]].
    destruct (IHes vs eq_refl py_env Henv) as [pvs [Hpvs Hvs]].
    exists (pv :: pvs); split; cbn; constructor; assumption.
  - intros env e es m He IHe vs Heq; discriminate.
  - intros env e es v m He IHe Hes IHes vs Heq; discriminate.
  - (* 引数なし *)
    intros env vf v Heq py_env pvf pf Henv Hrel Hpf; inversion Heq; subst.
    exists pvf; split; assumption.
  - (* 引数を一つ適用してから、残りを適用 *)
    intros env vf a rest va vf' r Ha IHa Hcall IHcall Hrest IHrest
      v Heq py_env pvf pf Henv Hrel Hpf.
    destruct (IHa va eq_refl py_env Henv) as [pa [Hpa Hra]].
    destruct (IHcall vf' eq_refl pvf pa Hrel Hra) as [pf' [Hpf' Hrf']].
    cbn [map fold_left].
    eapply IHrest; eauto using pyeval_call.
  - intros env vf a rest m Ha IHa v Heq; discriminate.
  - intros env vf a rest va m Ha IHa Hcall IHcall v Heq; discriminate.
  - (* 通常のクロージャ呼び出し *)
    intros env b v r Hb IHb w Heq pf pa Hf Ha.
    inversion Hf; subst.
    match goal with Henv : environment_relation env ?pe |- _ =>
      destruct (IHb w eq_refl _ (environment_relation_push env pe v pa Henv Ha))
        as [pw [Hpw Hw]]
    end.
    exists pw; split; [apply pycall_clos; exact Hpw | exact Hw].
  - (* 局所再帰クロージャ呼び出し *)
    intros env defs i b v r Hnth Hb IHb w Heq pf pa Hf Ha.
    destruct (recursive_call_context env defs i b v pf pa Hf Ha Hnth)
      as [body_env [Hbodyenv Hcontext]].
    destruct (IHb w Heq body_env Hbodyenv) as [pw [Hpw Hw]].
    exists pw; split; [apply Hcontext; exact Hpw | exact Hw].
  - (* 現在の value_relation は VGFix を含まない。 *)
    intros env gs bodies j b v r Hnth Hb IHb w Heq pf pa Hf Ha.
    inversion Hf.
Qed.

(** MiniML の式 [ml_expr] が、グローバル環境 [ml_globals] だけの環境 ([init_env ml_globals])
    のもとで値 [v] に評価される ([Ok v]) なら、[ml_expr] を翻訳した Python の式を、
    対応する Python の環境 [py_env] で評価すると、[v] に対応する値になる。
    局所変数がないので、環境の対応は、グローバル環境の対応 ([globals_relation]) だけでよい。

    前提を [Ok] の場合に限るのは、Rocq の型検査を通った項から作った MiniML は、
    停止し、例外にも行き詰まりにもならないため (Rocq 処理系が正しいという仮定の一部)。
    [evaluate] 自体の定義は変えない。 *)
Theorem translate_correct py_env ml_globals ml_expr v :
  evaluate (init_env ml_globals) ml_expr (Ok v) ->
  globals_relation ml_globals py_env ->
  exists pv, pyevaluate py_env (translate ml_expr) (Ok pv) /\ value_relation v pv.
Proof.
  intros Hevaluate Hglobals.
  exact (translate_aux_correct py_env (init_env ml_globals) ml_expr v Hevaluate
           (ER (init_env ml_globals) py_env (LR_nil py_env) Hglobals)).
Qed.

(** * プログラムの翻訳の正しさ *)

(** 未定義 (TODO): 次を含む整形条件。
    - グローバルの参照は、より前の宣言か同じ fix 群のものに限る
      (Python 側の簡易モデルは作られた時点の環境を捕捉するため、前方参照を扱えない)
    - [Pusual] の分岐の [ml_ident] の個数が、コンストラクタの引数個数と一致する
    - [Pwild] の分岐の [ml_ident] の列が空
    - [MLfix] の各 def が [MLlam] *)
Parameter well_formed_program : list ml_decl -> Prop.

(** ** 初期のグローバル環境 ([Extraction Constant] で指定した項)

    [Extraction Constant] の項は、Python のソースの文字列として、出力の冒頭に
    [g_<名前> = <式>] で出力される。翻訳器は、その式も、Rocq の公理の本体も見ない
    ([pyexpr] で表現しない。検証の対象外)。そこで、定理は、初期のグローバル環境を引数にとる:

    - [ml_globals0] (MiniML 側) と [py_env0] (Python 側) が、[globals_relation] で対応する
      ([Extraction Constant] した項の Python の値が、MiniML 側の値に対応するという、
      **信頼の基盤の仮定**。定理は、この仮定が成り立つ範囲でだけ成り立つ)
    - [py_env0] は、出力の冒頭の補助関数 [raise_] を束縛している ([prelude_env] の内容)

    これらは、下の Section [Externals] の [Parameter] / [Axiom] として宣言する。
    外部の項を何も使わないときは、[ml_globals0 = []] と [py_env0 = prelude_env] で、
    どちらの公理も成り立つ。

    制限 (未対応): 外部の項が、関数の値 (呼び出される Python の関数) のときの対応は、まだない。
    [value_relation] の関数の値は、翻訳された本体のクロージャだけで、外部の Python の関数を
    呼ぶ規則が、[pycall] にも MiniML の [apply_closure] にもない。いまは、外部の項が
    関数でない値 (データ) のときだけ、[globals_relation] を満たせる。 *)
Section Externals.

  (** 初期のグローバル環境 (MiniML 側と Python 側)。信頼の基盤の公理として宣言するので、
      定理の statement には現れない ([Print Assumptions] には現れる)。 *)
  Parameter ml_globals0 : genv.
  Parameter py_env0 : penv.

  (** 外部の項の対応 (信頼の基盤) *)
  Axiom externals_related : globals_relation ml_globals0 py_env0.

  (** 補助関数 [raise_] が束縛されている *)
  Axiom prelude_included : plookup PyRuntimeRaise py_env0 = Some PyVRaise.

  Theorem translate_program_correct :
    forall ml_program final_globals,
      well_formed_program ml_program ->
      run ml_globals0 ml_program (Ok final_globals) ->
      exists py_env,
        pyrun py_env0 (translate_program ml_program) (Ok py_env) /\
        globals_relation final_globals py_env.
  Proof.
  Admitted.

  Theorem translate_program_correct_error :
    forall ml_program msg,
      well_formed_program ml_program ->
      run ml_globals0 ml_program (Error msg) ->
      pyrun py_env0 (translate_program ml_program) (Error msg).
  Proof.
  Admitted.

End Externals.
