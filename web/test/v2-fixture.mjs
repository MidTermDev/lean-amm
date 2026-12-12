// Public account state captured from the local LiteSVM fixture, using v2's
// 44,616-byte build 487a7a9b and the tests-v2 runtime feature set. No network.
// A is Token-2022 (100 bps capped at 1,000,000, delegate, freeze and pause).
// B uses SPL Token. Send 1e9 A + 4e9 B, collect 1% in B and compound half
// of the LP share. Then swap 1e7 A for B and 4e7 B for A. Amounts are raw.
// Each base64 payload omits trailing zeroes up to its account length.
export const snapshot = {
  "accounts": [
    {
      "name": "clock",
      "pubkey": "SysvarC1ock11111111111111111111111111111111",
      "owner": "Sysvar1111111111111111111111111111111111111",
      "length": 40,
      "data": "AqxlGwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABQQg8="
    },
    {
      "name": "pool",
      "pubkey": "DdAdbtmW9S6zPjz1Yd1WAQuZ9Pkn2KpXhmJZiFCwbXat",
      "owner": "11157t3sqMV725NVRLrVQbAu98Jjfk1uCKehJnXXQs",
      "length": 1024,
      "data": "TEVBTkFNTTL/BgYCAAEAAAAAAAVvAAIXK43/T1oydA4nGQTX4Yj6jmztUc4VBhOfAAAABCRcgGBOa3GBhjekCeZgYwcEVoy23m1e4uAPMmItiNOHlZ5vF80pqowAbKx/50/HkgGLua1pMPnohUmWL/YpVStYCdioHzV1BwLqnYbWIJzk8+CbSA7JkLxhsLmkiNiR8SzOFRFl8tu5IAoOrtmUIl+l++0ZQicx6gWYafBqNIo7AAAAAHkFde4AAAAAAAAAAAAAAAAAAAAAAAAAAMVQJncAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAHevAkK+CQAAAAAAAAAAAAAAAAAAAAAA5ogEAAAAAAAAAAAAAAAAAO8FAwAAAAAAgJaYAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAABQQg8AAAAAAIgTAAAAAAAAAAAAAAAAAABQQg8AAAAAAAAAAAAAAAAAAAAAAAAAAAAAKGvuAAAAAAIQAIQAAAAAAQAAAAAAAAB+lA7LNRhUrk4MIumr1dtsEM0WZP19gQ/Hjl/L/0bBedPOiA4k0GUDa9hbPglQgOHbVteR6wHF3G32ANfD8Y7W086IDiTQZQNr2Fs+CVCA4dtW15HrAcXcbfYA18PxjtYAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAANPOiA4k0GUDa9hbPglQgOHbVteR6wHF3G32ANfD8Y7W"
    },
    {
      "name": "position",
      "pubkey": "2MMebm7XXhuwviYRquTtWFwYxDEHwLCtRy5ZULGMJpej",
      "owner": "11157t3sqMV725NVRLrVQbAu98Jjfk1uCKehJnXXQs",
      "length": 320,
      "data": "TEVBTlBPUzK7kArIVvbBMfRgIQZWKPUfCVUaA7T0BAw4sADpgtDqdRObH8dcdg6+slPAAfr8yHPw+8LcOtAItgx3ZOxVIMsZxVAmdw=="
    },
    {
      "name": "nftAccount",
      "pubkey": "98yJPgXkSbJQfVjxxvbHZQFVQVJKzdVEy995AtcxhoeA",
      "owner": "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA",
      "length": 165,
      "data": "E5sfx1x2Dr6yU8AB+vzIc/D7wtw60Ai2DHdk7FUgyxl+lA7LNRhUrk4MIumr1dtsEM0WZP19gQ/Hjl/L/0bBeQEAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQ=="
    },
    {
      "name": "mintA",
      "pubkey": "111FJo4zLAGU9nzTWa6EnbV4VAmtG4FR8kcokrtZYr",
      "owner": "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb",
      "length": 351,
      "data": "AQAAANPOiA4k0GUDa9hbPglQgOHbVteR6wHF3G32ANfD8Y7WAIDGpH6NAwAGAQEAAADTzogOJNBlA2vYWz4JUIDh21bXkesBxdxt9gDXw/GO1gAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQEAbADTzogOJNBlA2vYWz4JUIDh21bXkesBxdxt9gDXw/GO1tPOiA4k0GUDa9hbPglQgOHbVteR6wHF3G32ANfD8Y7WAAAAAAAAAAAAAAAAAAAAAEBCDwAAAAAAZAAAAAAAAAAAAEBCDwAAAAAAZAAMACAA086IDiTQZQNr2Fs+CVCA4dtW15HrAcXcbfYA18PxjtYaACEA086IDiTQZQNr2Fs+CVCA4dtW15HrAcXcbfYA18PxjtY="
    },
    {
      "name": "mintB",
      "pubkey": "111BuZ6b86gm7XhxjvTakhRvxSMjXp2GqgifkNUmDK",
      "owner": "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA",
      "length": 82,
      "data": "AQAAANPOiA4k0GUDa9hbPglQgOHbVteR6wHF3G32ANfD8Y7WAIDGpH6NAwAGAQ=="
    },
    {
      "name": "vaultA",
      "pubkey": "44kMfTvQJ6upxJzaWMzxs1rnkhTxGYBTHNYomZfUxvpE",
      "owner": "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb",
      "length": 186,
      "data": "AAAABW8AAhcrjf9PWjJ0DicZBNfhiPqObO1RzhUGE5+I2JHxLM4VEWXy27kgCg6u2ZQiX6X77RlCJzHqBZhp8Go0ijsAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAgcAAAACAAgA4MgQAAAAAAAb"
    },
    {
      "name": "vaultB",
      "pubkey": "HZurDL16GCyGucywPNf1iH3Hv4Y1f3j8ALsTr6AMcbtw",
      "owner": "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA",
      "length": 165,
      "data": "AAAABCRcgGBOa3GBhjekCeZgYwcEVoy23m1e4uAPMmKI2JHxLM4VEWXy27kgCg6u2ZQiX6X77RlCJzHqBZhp8E6UfO4AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAQ=="
    }
  ],
  "rent": {
    "82": 540750,
    "165": 754475,
    "320": 1153600,
    "1024": 2966400
  }
};
