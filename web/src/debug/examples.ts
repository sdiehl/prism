// Pinned console answers travel with the examples. Every timeline is computed in the worker.
export const examples = [
  {
    title: "The missing discount",
    source: `effect Pricing
  discount() : Int

fn charge(price : Int) =
  let saving = discount()
  let total = price + saving
  println(total)

fn main() =
  -- First sale, no discount
  handle charge(100) with
    discount() resume k => k(0)
    return r => r

  -- Why does a coupon of 20 raise the total to 120?
  let coupon = read_int()
  handle charge(100) with
    discount() resume k => k(coupon)
    return r => r`,
    inputs: [20],
    alternates: [0],
  },
  {
    title: "A day on a budget",
    source: `fn spend(balance : Int, cost : Int) =
  if cost > balance then
    println("Declined")
    balance
  else
    println("Paid")
    balance - cost

fn main() =
  -- Try a budget of 60, then spend 35 on lunch.
  let budget = read_int()
  println(budget)
  let lunch = read_int()
  let remaining = spend(budget, lunch)
  println(remaining)

  -- Dinner at 40 is declined. Fork again and try 20.
  let dinner = read_int()
  let balance = spend(remaining, dinner)
  println(balance)`,
    inputs: [100, 35, 40],
    alternates: [60, 75, 20],
  },
  {
    title: "Hello, arithmetic",
    source: `fn main() =
  -- Step forward to watch x and y appear.
  let x = 6
  let y = x * 7
  println(y)`,
    inputs: [],
  },
  {
    title: "A changing counter",
    source: `effect Counter
  add(Int) : Unit

fn main() =
  -- Jump between writes to see count change.
  var count := 2
  let increment = read_int()
  handle add(increment) with
    add(delta) resume k =>
      count := count + delta
      k(())
    return r => r
  println(count)
  count := count * 2
  println(count)`,
    inputs: [3],
    alternates: [7],
  },
  {
    title: "Approve a withdrawal",
    source: `effect Account
  withdraw(Int) : Bool

fn purchase(amount : Int) =
  if withdraw(amount) then
    println("Approved")
  else
    println("Declined")

fn main() =
  var balance := 80
  -- Try an amount above 80 to see the payment declined.
  let amount = read_int()
  handle purchase(amount) with
    withdraw(value) resume k =>
      if value > balance then
        k(false)
      else
        balance := balance - value
        k(true)
    return r => r
  println(balance)`,
    inputs: [45],
    alternates: [90],
  },
  {
    title: "Recursive countdown",
    source: `fn countdown(n : Int) =
  if n == 0 then
    println("Liftoff!")
  else
    println(n)
    countdown(n - 1)

fn main() =
  -- Watch the call stack grow as the count runs down.
  let start = read_int()
  countdown(start)`,
    inputs: [5],
    alternates: [2],
  },
];
