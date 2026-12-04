module
prelude
public import Qed.Client
public import Qed.Ui
open Qed

namespace Signup

style shell:
  max-width: 30rem
  margin: 3rem auto
  padding: 0 Ui.Theme.spaceLg

style feedback:
  margin-top: Ui.Theme.spaceMd

end Signup

schema Account:
  email : String where '@' in email, email.length >= 3
  age   : Nat    where age >= 18
  born  : Date
  agree : Bool   where agree
  plan  : select([("free", "Free"), ("pro", "Pro")])

component Signup:
  state submitted : Account?
  view:
    <main {Ui.Theme} {Signup.shell}>
      <Ui.Card title="Create account" subtitle="Schema validation proved at compile time">
        <Account.Form reset onSubmit={submitted = some(_)}/>
        {if let some(acc) = submitted:
          <div {Signup.feedback}>
            <Ui.Alert tone={.success} title="Account created">
              Created account for {acc.email} ({acc.plan} plan).
            </Ui.Alert>
          </div>}
      </Ui.Card>
    </main>
