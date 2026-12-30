# Typechecker model

Run `lake --wfail build Tc` from `models/`. This checks the proofs and the [unification examples](UnifyCases.lean).

[Algorithm.lean](Algorithm.lean) solves first-order type equations with closed effect rows. Named variables are rigid. Type existentials can be solved, including inside a label argument. An occurs check rejects cycles. Quantifiers and open row tails are outside this fragment.

For example, unifying `{State(?0), IO}` with `{IO, State(Int)}` binds `?0` to `Int`. Add a second `State` to just one side and the equation fails. Each copy needs its own handler. Equal names pair in their original order.

[Equality.lean](Equality.lean) checks the proposed substitution against the original inputs. Function parameters, latent effects and results must all agree. Row comparison uses the existing stable multiset order and compares the substituted label arguments structurally. The kernel can evaluate the insertion sort used here. Its agreement with the model's merge sort is proved.

[Soundness.lean](Soundness.lean) proves that every successful result equates the inputs after substitution. `unifyRow_labels` also gives a permutation of the substituted labels, including their arguments and multiplicities. These results concern successful calls. They establish neither completeness nor most general solutions.

The directory also covers kind checking and substitution. Expression inference still always rejects. The subsystem predicates and historical Rust boundary remain placeholders. The proofs do not establish soundness of the production compiler.
