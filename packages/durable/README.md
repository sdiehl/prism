# Durable

Run cooperative tasks with `run_timed`. Use `delay_ms` to park one fiber or `retry(count, ms, task)` to retry an explicit `Err`. Attempt zero runs immediately. A restart counts time spent offline toward the delay.

```sh
prism run tests/Workflow.pr --durable work.log
```

Run it again with the same journal. The second run leaves `order` alone.
