# timedelta

Combine signed durations from `Time` and find Western Easter Sunday. A day is 24 hours. Easter is midnight UTC for years 1583 through 9999.

```prism
import Timedelta (days, easter, timedelta)
import Time (format_rfc3339, hours, wall_add)

fn main() =
  let Some(sunday) = easter(2027) else fail()
  let brunch = timedelta([days(1), hours(10)])
  println(format_rfc3339(wall_add(sunday, brunch)))
```

This prints `2027-03-29T10:00:00Z`. Run `prism test` for the calendar tests.
